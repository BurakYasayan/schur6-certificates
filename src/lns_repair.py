#!/usr/bin/env python3
"""High-power Large Neighborhood Search + SAT (LNS-SAT) repairer for Schur colorings.

Reads any coloring (.txt or .json), computes exact Schur conflicts (including 2x = z),
selects smart free-variable neighborhoods F around conflicting triples, simplifies the
induced CNF (unit pruning, single-color binary clauses, domain-empty fast UNSAT check),
and calls Kissat / CaDiCaL / PySAT to repair conflicts to 0 (or monotone descent via
--allow-partial).
"""

from __future__ import annotations

import argparse
import json
import random
import sys
import time
from collections import deque
from pathlib import Path
from typing import Any

import numpy as np

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from sat_common import (  # noqa: E402
    CHECKPOINTS_DIR,
    encode_sinz_atmost,
    find_schur_conflicts,
    hamming_distance,
    infer_colors,
    load_coloring,
    save_coloring_checkpoint,
    solve_clauses,
)

NEIGH_MODES = ("sumgraph", "hybrid", "kempe2", "kempe3", "pal_sumgraph", "middle_plus")


class TripleIndex:
    """Precomputed vectorized Schur triples split into distinct (x < y < z) and doubling (2x = z)."""

    def __init__(self, n: int) -> None:
        self.n = n
        dx_parts: list[np.ndarray] = []
        dy_parts: list[np.ndarray] = []
        dz_parts: list[np.ndarray] = []

        sx_list: list[int] = []
        sz_list: list[int] = []

        for x in range(1, n // 2 + 1):
            sx_list.append(x)
            sz_list.append(2 * x)
            if x + 1 <= n - x:
                ys = np.arange(x + 1, n - x + 1, dtype=np.int32)
                dx_parts.append(np.full(ys.shape, x, dtype=np.int32))
                dy_parts.append(ys)
                dz_parts.append(x + ys)

        self.sx = np.asarray(sx_list, dtype=np.int32)
        self.sz = np.asarray(sz_list, dtype=np.int32)
        if dx_parts:
            self.dx = np.concatenate(dx_parts)
            self.dy = np.concatenate(dy_parts)
            self.dz = np.concatenate(dz_parts)
        else:
            self.dx = np.empty(0, dtype=np.int32)
            self.dy = np.empty(0, dtype=np.int32)
            self.dz = np.empty(0, dtype=np.int32)

    def find_conflicts(self, c_arr: np.ndarray) -> list[tuple[int, int, int, int]]:
        """Return all violating triples (x, y, z, color) using 1-indexed c_arr."""
        out: list[tuple[int, int, int, int]] = []
        if self.sx.size:
            csx = c_arr[self.sx]
            csz = c_arr[self.sz]
            hits = np.flatnonzero(csx == csz)
            for idx in hits.tolist():
                x = int(self.sx[idx])
                out.append((x, x, int(self.sz[idx]), int(csx[idx])))
        if self.dx.size:
            cdx = c_arr[self.dx]
            cdy = c_arr[self.dy]
            cdz = c_arr[self.dz]
            hits = np.flatnonzero((cdx == cdy) & (cdy == cdz))
            for idx in hits.tolist():
                out.append((int(self.dx[idx]), int(self.dy[idx]), int(self.dz[idx]), int(cdx[idx])))
        out.sort()
        return out

    def sumgraph_scores(
        self,
        c_arr: np.ndarray,
        seed_mask: np.ndarray,
    ) -> np.ndarray:
        """Rank positions 1..N by weighted blocker/near-conflict connections to seed_mask."""
        n = self.n
        scores = np.zeros(n + 1, dtype=np.float64)

        if self.dx.size:
            in_x = seed_mask[self.dx]
            in_y = seed_mask[self.dy]
            in_z = seed_mask[self.dz]
            touch = in_x | in_y | in_z
            if np.any(touch):
                tx = self.dx[touch]
                ty = self.dy[touch]
                tz = self.dz[touch]
                ix = in_x[touch]
                iy = in_y[touch]
                iz = in_z[touch]
                cx = c_arr[tx]
                cy = c_arr[ty]
                cz = c_arr[tz]

                eq_yz = cy == cz
                eq_xz = cx == cz
                eq_xy = cx == cy
                near = eq_yz | eq_xz | eq_xy

                # Direct blocker weight (+10.0) when seed element hits two matching colors
                w_x = np.where(iy & eq_xz, 10.0, 0.0) + np.where(iz & eq_xy, 10.0, 0.0)
                w_y = np.where(ix & eq_yz, 10.0, 0.0) + np.where(iz & eq_xy, 10.0, 0.0)
                w_z = np.where(ix & eq_yz, 10.0, 0.0) + np.where(iy & eq_xz, 10.0, 0.0)

                # Near-conflict (+2.5) and base sumgraph adjacency (+0.4)
                base_w = np.where(near, 2.5, 0.4)
                w_x = np.where(~ix, w_x + base_w, 0.0)
                w_y = np.where(~iy, w_y + base_w, 0.0)
                w_z = np.where(~iz, w_z + base_w, 0.0)

                scores += np.bincount(tx, weights=w_x, minlength=n + 1)
                scores += np.bincount(ty, weights=w_y, minlength=n + 1)
                scores += np.bincount(tz, weights=w_z, minlength=n + 1)

        if self.sx.size:
            in_sx = seed_mask[self.sx]
            in_sz = seed_mask[self.sz]
            touch_s = in_sx ^ in_sz
            if np.any(touch_s):
                sx_t = self.sx[touch_s]
                sz_t = self.sz[touch_s]
                scores += np.bincount(sx_t, weights=np.where(~in_sx[touch_s], 8.0, 0.0), minlength=n + 1)
                scores += np.bincount(sz_t, weights=np.where(~in_sz[touch_s], 8.0, 0.0), minlength=n + 1)

        scores[0] = -1.0
        scores[seed_mask] = -1.0
        return scores


def _find_color_hit_sets(
    triples: TripleIndex,
    c_arr: np.ndarray,
    u: int,
    k: int,
    selected: set[int],
    rng: random.Random,
) -> dict[int, list[int]]:
    """For element u, return a compact hitting set H[col] of fixed elements blocking u from color col."""
    cur_c = int(c_arr[u])
    forced_singles: dict[int, set[int]] = {col: set() for col in range(1, k + 1)}
    pair_blockers: dict[int, list[tuple[int, int]]] = {col: [] for col in range(1, k + 1)}

    if triples.sx.size:
        m1 = triples.sx == u
        for idx in np.flatnonzero(m1).tolist():
            z = int(triples.sz[idx])
            if z not in selected:
                forced_singles[int(c_arr[z])].add(z)
        m2 = triples.sz == u
        for idx in np.flatnonzero(m2).tolist():
            x = int(triples.sx[idx])
            if x not in selected:
                forced_singles[int(c_arr[x])].add(x)

    if triples.dx.size:
        mask_u = (triples.dx == u) | (triples.dy == u) | (triples.dz == u)
        for idx in np.flatnonzero(mask_u).tolist():
            a, b, c = int(triples.dx[idx]), int(triples.dy[idx]), int(triples.dz[idx])
            if a == u:
                o1, o2 = b, c
            elif b == u:
                o1, o2 = a, c
            else:
                o1, o2 = a, b
            if o1 in selected or o2 in selected:
                continue
            ca, cb = int(c_arr[o1]), int(c_arr[o2])
            if ca == cb:
                pair_blockers[ca].append((o1, o2))

    hit_sets: dict[int, list[int]] = {}
    for col in range(1, k + 1):
        if col == cur_c:
            continue
        chosen: set[int] = set(forced_singles[col])
        rem_pairs = [p for p in pair_blockers[col] if p[0] not in chosen and p[1] not in chosen]
        # Greedy set-cover hitting set over remaining blocking pairs (randomized tie-breaks)
        while rem_pairs:
            freq: dict[int, int] = {}
            for p0, p1 in rem_pairs:
                freq[p0] = freq.get(p0, 0) + 1
                freq[p1] = freq.get(p1, 0) + 1
            best_elem = max(freq.keys(), key=lambda e: (freq[e], rng.random()))
            chosen.add(best_elem)
            rem_pairs = [p for p in rem_pairs if p[0] != best_elem and p[1] != best_elem]
        hit_sets[col] = sorted(chosen)
    return hit_sets


def _quick_prop_status(
    triples: TripleIndex,
    c_arr: np.ndarray,
    k: int,
    selected: set[int],
) -> tuple[dict[int, set[int]], set[int], set[int]]:
    """Fast 1-free + 2-free domain & singleton propagation check over `selected`.

    Returns (allowed_dict, forced_dict_keys, empty_nodes).
    """
    n = triples.n
    is_free = np.zeros(n + 1, dtype=bool)
    for u in selected:
        is_free[u] = True
    allowed: dict[int, set[int]] = {u: set(range(1, k + 1)) for u in selected}
    binaries: set[tuple[int, int, int]] = set()

    if triples.sx.size:
        sx_f = is_free[triples.sx]
        sz_f = is_free[triples.sz]
        for idx in np.flatnonzero(sx_f & (~sz_f)).tolist():
            allowed[int(triples.sx[idx])].discard(int(c_arr[triples.sz[idx]]))
        for idx in np.flatnonzero((~sx_f) & sz_f).tolist():
            allowed[int(triples.sz[idx])].discard(int(c_arr[triples.sx[idx]]))
        for idx in np.flatnonzero(sx_f & sz_f).tolist():
            u, v = int(triples.sx[idx]), int(triples.sz[idx])
            if u > v:
                u, v = v, u
            for col in range(1, k + 1):
                binaries.add((u, v, col))

    if triples.dx.size:
        fx = is_free[triples.dx]
        fy = is_free[triples.dy]
        fz = is_free[triples.dz]
        nf = fx.astype(np.int8) + fy.astype(np.int8) + fz.astype(np.int8)
        idx1 = np.flatnonzero(nf == 1)
        if idx1.size:
            dx1, dy1, dz1 = triples.dx[idx1], triples.dy[idx1], triples.dz[idx1]
            fx1, fy1, fz1 = fx[idx1], fy[idx1], fz[idx1]
            cx1, cy1, cz1 = c_arr[dx1], c_arr[dy1], c_arr[dz1]
            for u, col in zip(dx1[fx1 & (cy1 == cz1)].tolist(), cy1[fx1 & (cy1 == cz1)].tolist()):
                allowed[u].discard(col)
            for u, col in zip(dy1[fy1 & (cx1 == cz1)].tolist(), cx1[fy1 & (cx1 == cz1)].tolist()):
                allowed[u].discard(col)
            for u, col in zip(dz1[fz1 & (cx1 == cy1)].tolist(), cx1[fz1 & (cx1 == cy1)].tolist()):
                allowed[u].discard(col)

        idx2 = np.flatnonzero(nf == 2)
        if idx2.size:
            dx2, dy2, dz2 = triples.dx[idx2], triples.dy[idx2], triples.dz[idx2]
            fx2, fy2 = fx[idx2], fy[idx2]
            cx2, cy2, cz2 = c_arr[dx2], c_arr[dy2], c_arr[dz2]
            for i in range(idx2.size):
                if not fx2[i]:
                    u, v, col = int(dy2[i]), int(dz2[i]), int(cx2[i])
                elif not fy2[i]:
                    u, v, col = int(dx2[i]), int(dz2[i]), int(cy2[i])
                else:
                    u, v, col = int(dx2[i]), int(dy2[i]), int(cz2[i])
                if u > v:
                    u, v = v, u
                binaries.add((u, v, col))

    bin_adj: dict[int, list[tuple[int, int]]] = {u: [] for u in selected}
    for u, v, col in binaries:
        bin_adj[u].append((v, col))
        bin_adj[v].append((u, col))

    empty_nodes: set[int] = {u for u, dom in allowed.items() if not dom}
    forced: dict[int, int] = {}
    q = deque(u for u, dom in allowed.items() if len(dom) == 1)
    enq = set(q)
    while q:
        u = q.popleft()
        if not allowed[u]:
            empty_nodes.add(u)
            continue
        ku = next(iter(allowed[u]))
        forced[u] = ku
        for v, col in bin_adj[u]:
            if col == ku and v in allowed and v not in forced:
                if col in allowed[v]:
                    allowed[v].discard(col)
                    if not allowed[v]:
                        empty_nodes.add(v)
                    elif len(allowed[v]) == 1 and v not in enq:
                        q.append(v)
                        enq.add(v)

    return allowed, set(forced.keys()), empty_nodes


def _unlock_bottlenecks(
    triples: TripleIndex,
    c_arr: np.ndarray,
    k: int,
    selected: set[int],
    conf_elems: set[int],
    budget: int,
    rng: random.Random,
    attempt_idx: int,
) -> None:
    """Propagation-guided bottleneck expansion so conflict elements and neighbors stay movable."""
    for rnd in range(15):
        if len(selected) >= budget:
            break
        allowed, forced_set, empty_nodes = _quick_prop_status(triples, c_arr, k, selected)
        choked_conf = [u for u in sorted(conf_elems) if u in empty_nodes or len(allowed[u]) <= 1]
        choked_other = [u for u in sorted(selected) if u not in conf_elems and (u in empty_nodes or u in forced_set)]

        targets = choked_conf + choked_other
        if not targets:
            if rnd == 0:
                targets = sorted(conf_elems)
            else:
                break

        candidates: list[tuple[int, int, list[int]]] = []
        for u in targets[:24]:
            hits = _find_color_hit_sets(triples, c_arr, u, k, selected, rng)
            # Only consider colors that actually still have >=1 fixed blocker left to free
            non_empty = [(col, h_list) for col, h_list in hits.items() if len(h_list) > 0]
            if not non_empty:
                continue
            non_empty.sort(key=lambda kv: (len(kv[1]), rng.random()))
            pick_idx = (attempt_idx % min(len(non_empty), 2)) if (rnd == 0 and u in conf_elems) else 0
            _, h_list = non_empty[pick_idx]
            # Slightly prefer conflict elements when cost is comparable
            priority = len(h_list) if u in conf_elems else (len(h_list) + 2)
            candidates.append((priority, u, h_list))

        if not candidates:
            break
        candidates.sort(key=lambda item: (item[0], rng.random()))
        added_any = False
        # Unlock top cheapest choked bottlenecks per round so we re-propagate immediately!
        for _, _, h_list in candidates[:3]:
            if len(selected) >= budget:
                break
            for elem in h_list:
                if elem not in selected:
                    selected.add(elem)
                    added_any = True
                    if len(selected) >= budget:
                        break
        if not added_any:
            break


def select_free_window(
    triples: TripleIndex,
    coloring: list[int],
    conflicts: list[tuple[int, int, int, int]],
    k: int,
    window: int,
    mode: str,
    pal_mod: int,
    rng: random.Random,
    attempt_idx: int = 0,
) -> list[int]:
    """Select a free variable set F of size `window` (always containing all conflict elements)."""
    n = triples.n
    c_arr = np.asarray([0] + coloring, dtype=np.int32)

    conf_elems: set[int] = set()
    conf_colors: list[int] = []
    for x, y, z, col in conflicts:
        conf_elems.add(x)
        conf_elems.add(y)
        conf_elems.add(z)
        conf_colors.append(col)

    target_w = min(n, max(window, len(conf_elems)))
    selected: set[int] = set(conf_elems)
    if len(selected) >= target_w:
        return sorted(selected)

    # First unlock minimal blocker sets around conflict bottlenecks so SAT doesn't hit trivial empty domains.
    if mode not in ("kempe2", "kempe3"):
        unlock_cap = min(target_w, len(conf_elems) + int(0.75 * (target_w - len(conf_elems))))
        _unlock_bottlenecks(triples, c_arr, k, selected, conf_elems, unlock_cap, rng, attempt_idx)
        if len(selected) >= target_w:
            return sorted(selected)

    seed_mask = np.zeros(n + 1, dtype=bool)
    for u in selected:
        seed_mask[u] = True

    hop1_scores = triples.sumgraph_scores(c_arr, seed_mask)

    # Build 2-hop scores from top 1-hop neighbors.
    hop1_top_k = min(32, n)
    cand_order_h1 = np.argsort(-hop1_scores)
    hop2_mask = seed_mask.copy()
    added_h1 = 0
    for idx in cand_order_h1.tolist():
        if idx >= 1 and hop1_scores[idx] > 0:
            hop2_mask[idx] = True
            added_h1 += 1
            if added_h1 >= hop1_top_k:
                break
    hop2_scores = triples.sumgraph_scores(c_arr, hop2_mask)
    combined_scores = hop1_scores + 0.25 * np.maximum(hop2_scores, 0.0)

    def add_mirrors(elem: int) -> None:
        if pal_mod > 0:
            m = pal_mod - elem
            if 1 <= m <= n and len(selected) < target_w:
                selected.add(m)

    # Rank candidates with small multiplicative RNG jitter for attempt diversity.
    jitter = np.array([1.0 + rng.uniform(0.0, 0.20 if attempt_idx > 0 else 0.05) for _ in range(n + 1)])
    noisy_scores = combined_scores * jitter

    if mode == "sumgraph":
        order = np.argsort(-noisy_scores).tolist()
        for idx in order:
            if idx < 1 or idx in selected:
                continue
            selected.add(idx)
            if len(selected) >= target_w:
                break

    elif mode == "pal_sumgraph":
        for u in list(selected):
            add_mirrors(u)
        order = np.argsort(-noisy_scores).tolist()
        for idx in order:
            if idx < 1 or idx in selected:
                continue
            selected.add(idx)
            if len(selected) >= target_w:
                break
            add_mirrors(idx)
            if len(selected) >= target_w:
                break

    elif mode in ("kempe2", "kempe3"):
        n_cols = 2 if mode == "kempe2" else min(3, k)
        unique_conf_cols = list(dict.fromkeys(conf_colors))
        chosen_cols: list[int] = []
        rng.shuffle(unique_conf_cols)
        chosen_cols.extend(unique_conf_cols[:n_cols])
        if len(chosen_cols) < n_cols:
            # Pick helper colors with strong blocker connectivity or random diversity.
            col_scores: list[tuple[float, int]] = []
            for c_id in range(1, k + 1):
                if c_id in chosen_cols:
                    continue
                mask_c = c_arr == c_id
                s_c = float(np.sum(np.maximum(hop1_scores[mask_c], 0.0))) + rng.uniform(0.0, 5.0)
                col_scores.append((s_c, c_id))
            col_scores.sort(reverse=True)
            for _, c_id in col_scores:
                chosen_cols.append(c_id)
                if len(chosen_cols) >= n_cols:
                    break

        chosen_set = set(chosen_cols)
        # First include top sum-graph neighbors (any color) up to ~20% for boundary flexibility.
        boundary_cap = min(target_w, len(selected) + max(8, target_w // 6))
        order = np.argsort(-noisy_scores).tolist()
        for idx in order:
            if len(selected) >= boundary_cap:
                break
            if idx >= 1 and idx not in selected and combined_scores[idx] > 0:
                selected.add(idx)

        # Next fill primarily from elements in chosen Kempe color classes, ranked by sumgraph score + jitter.
        class_cands = [x for x in range(1, n + 1) if x not in selected and coloring[x - 1] in chosen_set]
        class_cands.sort(key=lambda x: -(noisy_scores[x] + rng.uniform(0.0, 2.0)))
        for idx in class_cands:
            selected.add(idx)
            if len(selected) >= target_w:
                break

        # Fallback if selected colors had fewer than target_w elements.
        if len(selected) < target_w:
            for idx in order:
                if idx >= 1 and idx not in selected:
                    selected.add(idx)
                    if len(selected) >= target_w:
                        break

    elif mode == "middle_plus":
        mid_center = (pal_mod // 2) if pal_mod > 0 else (n // 2)
        mid_half = max(15, target_w // 4)
        # First take top blockers around conflicts (~45% of budget).
        blocker_cap = min(target_w, len(selected) + max(10, (target_w - len(selected)) // 2))
        order = np.argsort(-noisy_scores).tolist()
        for idx in order:
            if len(selected) >= blocker_cap:
                break
            if idx >= 1 and idx not in selected:
                selected.add(idx)
        # Then add a randomized window around the middle block.
        mid_lo = max(1, mid_center - mid_half - rng.randint(0, 15))
        mid_hi = min(n, mid_center + mid_half + rng.randint(0, 15))
        mid_pool = [x for x in range(mid_lo, mid_hi + 1) if x not in selected]
        rng.shuffle(mid_pool)
        for idx in mid_pool:
            selected.add(idx)
            if len(selected) >= target_w:
                break
        if len(selected) < target_w:
            for idx in order:
                if idx >= 1 and idx not in selected:
                    selected.add(idx)
                    if len(selected) >= target_w:
                        break

    elif mode == "hybrid":
        # ~50% sumgraph, ~25% mirrors, ~25% random diversity
        sg_cap = min(target_w, len(selected) + max(10, int(0.50 * (target_w - len(selected)))))
        order = np.argsort(-noisy_scores).tolist()
        for idx in order:
            if len(selected) >= sg_cap:
                break
            if idx >= 1 and idx not in selected:
                selected.add(idx)
        mir_cap = min(target_w, len(selected) + max(5, int(0.50 * (target_w - len(selected)))))
        for u in list(selected):
            if len(selected) >= mir_cap:
                break
            add_mirrors(u)
        rem = [x for x in range(1, n + 1) if x not in selected]
        rng.shuffle(rem)
        for idx in rem:
            selected.add(idx)
            if len(selected) >= target_w:
                break
    else:
        raise ValueError(f"Unknown --neigh-mode {mode!r}")

    return sorted(selected)


def build_and_solve_lns_window(
    triples: TripleIndex,
    coloring: list[int],
    k: int,
    free_vars: list[int],
    solver: str = "kissat",
    timeout_sec: float = 10.0,
    seed: int = 1,
    amo: bool = True,
    unit_empty_check: bool = True,
    max_conflicts_target: int = 0,
) -> dict[str, Any]:
    """Build simplified LNS-SAT CNF for free_vars (fixed elsewhere) and solve."""
    n = triples.n
    c_arr = np.asarray([0] + coloring, dtype=np.int32)
    is_free = np.zeros(n + 1, dtype=bool)
    for u in free_vars:
        is_free[u] = True

    t0 = time.monotonic()

    # Fast check: 0-free triples must be conflict-free!
    if triples.sx.size:
        s_fixed = (~is_free[triples.sx]) & (~is_free[triples.sz])
        if np.any(s_fixed & (c_arr[triples.sx] == c_arr[triples.sz])):
            raise RuntimeError("Internal invariant broken: 0-free doubling conflict exists")
    if triples.dx.size:
        fx = is_free[triples.dx]
        fy = is_free[triples.dy]
        fz = is_free[triples.dz]
        nf = fx.astype(np.int8) + fy.astype(np.int8) + fz.astype(np.int8)
        d_fixed = nf == 0
        if np.any(d_fixed & (c_arr[triples.dx] == c_arr[triples.dy]) & (c_arr[triples.dy] == c_arr[triples.dz])):
            raise RuntimeError("Internal invariant broken: 0-free distinct conflict exists")
    else:
        fx = fy = fz = nf = np.empty(0, dtype=bool)

    # Exact mode (max_conflicts_target == 0): full CNF simplification + domain pruning + unit prop.
    if max_conflicts_target == 0:
        allowed: dict[int, set[int]] = {u: set(range(1, k + 1)) for u in free_vars}
        raw_binaries: set[tuple[int, int, int]] = set()  # (u, v, color) with u < v
        raw_ternaries: list[tuple[int, int, int]] = []

        # 1. Doubling triples S: 2x = z
        if triples.sx.size:
            sx_f = is_free[triples.sx]
            sz_f = is_free[triples.sz]
            # x free, z fixed -> prune c[z] from x
            for idx in np.flatnonzero(sx_f & (~sz_f)).tolist():
                allowed[int(triples.sx[idx])].discard(int(c_arr[triples.sz[idx]]))
            # x fixed, z free -> prune c[x] from z
            for idx in np.flatnonzero((~sx_f) & sz_f).tolist():
                allowed[int(triples.sz[idx])].discard(int(c_arr[triples.sx[idx]]))
            # both free -> binary for each color
            for idx in np.flatnonzero(sx_f & sz_f).tolist():
                u = int(triples.sx[idx])
                v = int(triples.sz[idx])
                if u > v:
                    u, v = v, u
                for col in range(1, k + 1):
                    raw_binaries.add((u, v, col))

        # 2. Distinct triples D: x < y < z
        if triples.dx.size:
            # n_free == 1 -> unit prune ONLY when the 2 fixed elements share the same color!
            idx1 = np.flatnonzero(nf == 1)
            if idx1.size:
                dx1 = triples.dx[idx1]
                dy1 = triples.dy[idx1]
                dz1 = triples.dz[idx1]
                fx1 = fx[idx1]
                fy1 = fy[idx1]
                fz1 = fz[idx1]
                cx1 = c_arr[dx1]
                cy1 = c_arr[dy1]
                cz1 = c_arr[dz1]

                # x free, y,z fixed and c[y]==c[z]
                mx = fx1 & (cy1 == cz1)
                for u, col in zip(dx1[mx].tolist(), cy1[mx].tolist()):
                    allowed[u].discard(col)
                # y free, x,z fixed and c[x]==c[z]
                my = fy1 & (cx1 == cz1)
                for u, col in zip(dy1[my].tolist(), cx1[my].tolist()):
                    allowed[u].discard(col)
                # z free, x,y fixed and c[x]==c[y]
                mz = fz1 & (cx1 == cy1)
                for u, col in zip(dz1[mz].tolist(), cx1[mz].tolist()):
                    allowed[u].discard(col)

            # n_free == 2 -> single binary clause on the fixed element's color!
            idx2 = np.flatnonzero(nf == 2)
            if idx2.size:
                dx2 = triples.dx[idx2]
                dy2 = triples.dy[idx2]
                dz2 = triples.dz[idx2]
                fx2 = fx[idx2]
                fy2 = fy[idx2]
                cx2 = c_arr[dx2]
                cy2 = c_arr[dy2]
                cz2 = c_arr[dz2]
                for i in range(idx2.size):
                    if not fx2[i]:
                        u, v, col = int(dy2[i]), int(dz2[i]), int(cx2[i])
                    elif not fy2[i]:
                        u, v, col = int(dx2[i]), int(dz2[i]), int(cy2[i])
                    else:
                        u, v, col = int(dx2[i]), int(dy2[i]), int(cz2[i])
                    if u > v:
                        u, v = v, u
                    raw_binaries.add((u, v, col))

            # n_free == 3 -> full 3-free triple
            idx3 = np.flatnonzero(nf == 3)
            if idx3.size:
                for i in idx3.tolist():
                    raw_ternaries.append((int(triples.dx[i]), int(triples.dy[i]), int(triples.dz[i])))

        # Immediate empty-domain check + optional unit propagation
        forced: dict[int, int] = {}
        if unit_empty_check:
            for u, dom in allowed.items():
                if not dom:
                    return {
                        "status": "UNSAT",
                        "reason": f"empty_domain_unit_prune:u={u}",
                        "prep_time_sec": round(time.monotonic() - t0, 5),
                        "wall_time_sec": 0.0,
                        "num_vars": 0,
                        "num_clauses": 0,
                        "decisions": 0,
                        "conflicts": 0,
                        "propagations": 0,
                        "free_count": len(free_vars),
                    }

            # Build adjacency on binaries + ternaries for clean singleton unit propagation
            bin_adj: dict[int, list[tuple[int, int]]] = {u: [] for u in free_vars}
            for u, v, col in raw_binaries:
                bin_adj[u].append((v, col))
                bin_adj[v].append((u, col))

            tern_adj: dict[int, list[tuple[int, int, int]]] = {u: [] for u in free_vars}
            for t in raw_ternaries:
                tern_adj[t[0]].append(t)
                tern_adj[t[1]].append(t)
                tern_adj[t[2]].append(t)

            queue = deque(u for u, dom in allowed.items() if len(dom) == 1)
            enqueued = set(queue)
            promoted_binaries: list[tuple[int, int, int]] = []

            def remove_color(target: int, col: int) -> bool:
                if target in forced:
                    return forced[target] != col
                dom = allowed[target]
                if col in dom:
                    dom.discard(col)
                    if not dom:
                        return False
                    if len(dom) == 1 and target not in enqueued:
                        queue.append(target)
                        enqueued.add(target)
                return True

            while queue:
                u = queue.popleft()
                if u in forced or not allowed[u]:
                    continue
                ku = next(iter(allowed[u]))
                forced[u] = ku
                for v, col in bin_adj[u]:
                    if col == ku:
                        if not remove_color(v, ku):
                            return {
                                "status": "UNSAT",
                                "reason": f"empty_domain_unit_prop:u={u}->v={v},c={ku}",
                                "prep_time_sec": round(time.monotonic() - t0, 5),
                                "wall_time_sec": 0.0,
                                "num_vars": 0,
                                "num_clauses": 0,
                                "decisions": 0,
                                "conflicts": 0,
                                "propagations": 0,
                                "free_count": len(free_vars),
                            }
                for a, b, c_pos in tern_adj[u]:
                    others = [p for p in (a, b, c_pos) if p != u]
                    o1, o2 = others[0], others[1]
                    if o1 in forced and o2 in forced:
                        if forced[o1] == ku and forced[o2] == ku:
                            return {
                                "status": "UNSAT",
                                "reason": f"ternary_unit_prop_conflict:({a},{b},{c_pos}),c={ku}",
                                "prep_time_sec": round(time.monotonic() - t0, 5),
                                "wall_time_sec": 0.0,
                                "num_vars": 0,
                                "num_clauses": 0,
                                "decisions": 0,
                                "conflicts": 0,
                                "propagations": 0,
                                "free_count": len(free_vars),
                            }
                    elif o1 in forced:
                        if forced[o1] == ku and not remove_color(o2, ku):
                            return {
                                "status": "UNSAT",
                                "reason": f"ternary_unit_prop_empty:({a},{b},{c_pos}),c={ku}",
                                "prep_time_sec": round(time.monotonic() - t0, 5),
                                "wall_time_sec": 0.0,
                                "num_vars": 0,
                                "num_clauses": 0,
                                "decisions": 0,
                                "conflicts": 0,
                                "propagations": 0,
                                "free_count": len(free_vars),
                            }
                    elif o2 in forced:
                        if forced[o2] == ku and not remove_color(o1, ku):
                            return {
                                "status": "UNSAT",
                                "reason": f"ternary_unit_prop_empty:({a},{b},{c_pos}),c={ku}",
                                "prep_time_sec": round(time.monotonic() - t0, 5),
                                "wall_time_sec": 0.0,
                                "num_vars": 0,
                                "num_clauses": 0,
                                "decisions": 0,
                                "conflicts": 0,
                                "propagations": 0,
                                "free_count": len(free_vars),
                            }
                    else:
                        if o1 > o2:
                            o1, o2 = o2, o1
                        promoted_binaries.append((o1, o2, ku))

            for pb in promoted_binaries:
                raw_binaries.add(pb)

        # If every free variable was forced by unit propagation, verify directly without solver!
        active_vars = [u for u in free_vars if u not in forced]
        if not active_vars:
            cand = list(coloring)
            for u, ku in forced.items():
                cand[u - 1] = ku
            rem_conf = find_schur_conflicts(cand)
            if not rem_conf:
                return {
                    "status": "SAT",
                    "coloring": cand,
                    "prep_time_sec": round(time.monotonic() - t0, 5),
                    "wall_time_sec": 0.0,
                    "num_vars": 0,
                    "num_clauses": 0,
                    "decisions": 0,
                    "conflicts": 0,
                    "propagations": 0,
                    "free_count": len(free_vars),
                    "forced_by_prop": len(forced),
                }
            return {
                "status": "UNSAT",
                "reason": "all_forced_has_conflict",
                "prep_time_sec": round(time.monotonic() - t0, 5),
                "wall_time_sec": 0.0,
                "num_vars": 0,
                "num_clauses": 0,
                "decisions": 0,
                "conflicts": 0,
                "propagations": 0,
                "free_count": len(free_vars),
            }

        # Allocate compact boolean variables only for (u, col) with u active and col in allowed[u].
        var_map: dict[tuple[int, int], int] = {}
        next_v = 1
        for u in active_vars:
            for col in sorted(allowed[u]):
                var_map[(u, col)] = next_v
                next_v += 1

        clauses: list[list[int]] = []
        # ALO + AMO
        for u in active_vars:
            dom = sorted(allowed[u])
            clauses.append([var_map[(u, c)] for c in dom])
            if amo and len(dom) >= 2:
                for i in range(len(dom)):
                    for j in range(i + 1, len(dom)):
                        clauses.append([-var_map[(u, dom[i])], -var_map[(u, dom[j])]])

        # Simplified binary clauses
        emitted_bin: set[tuple[int, int]] = set()
        for u, v, col in raw_binaries:
            if u in forced or v in forced:
                continue
            vu = var_map.get((u, col))
            vv = var_map.get((v, col))
            if vu is not None and vv is not None:
                pair = (vu, vv) if vu < vv else (vv, vu)
                if pair not in emitted_bin:
                    emitted_bin.add(pair)
                    clauses.append([-pair[0], -pair[1]])

        # Simplified ternary clauses
        emitted_tern: set[tuple[int, int, int]] = set()
        for a, b, c_pos in raw_ternaries:
            if a in forced or b in forced or c_pos in forced:
                continue
            common_cols = allowed[a] & allowed[b] & allowed[c_pos]
            for col in common_cols:
                va = var_map[(a, col)]
                vb = var_map[(b, col)]
                vc = var_map[(c_pos, col)]
                trip = tuple(sorted((va, vb, vc)))
                if trip not in emitted_tern:
                    emitted_tern.add(trip)
                    clauses.append([-trip[0], -trip[1], -trip[2]])

        num_vars = next_v - 1
        prep_time = time.monotonic() - t0
        solve_res = solve_clauses(num_vars, clauses, solver=solver, timeout_sec=timeout_sec, seed=seed)

        out: dict[str, Any] = {
            "status": solve_res["status"],
            "prep_time_sec": round(prep_time, 5),
            "wall_time_sec": round(float(solve_res["wall_time_sec"]), 4),
            "solver_time_sec": solve_res.get("solver_time_sec"),
            "num_vars": num_vars,
            "num_clauses": len(clauses),
            "decisions": solve_res.get("decisions"),
            "conflicts": solve_res.get("conflicts"),
            "propagations": solve_res.get("propagations"),
            "free_count": len(free_vars),
            "forced_by_prop": len(forced),
            "bin_clauses": len(emitted_bin),
            "tern_clauses": len(emitted_tern),
        }
        if solve_res["status"] == "SAT":
            true_vars = solve_res["true_vars"]
            cand = list(coloring)
            for u, ku in forced.items():
                cand[u - 1] = ku
            for u in active_vars:
                chosen = next(col for col in sorted(allowed[u]) if var_map[(u, col)] in true_vars)
                cand[u - 1] = chosen
            out["coloring"] = cand
        return out

    # Partial / Monotone-Descent mode (max_conflicts_target >= 1):
    # Relax active window triples with per-triple indicator r_t and Sinz sum(r_t) <= max_conflicts_target.
    var_map_p: dict[tuple[int, int], int] = {}
    next_vp = 1
    for u in free_vars:
        for col in range(1, k + 1):
            var_map_p[(u, col)] = next_vp
            next_vp += 1

    def alloc_p() -> int:
        nonlocal next_vp
        v = next_vp
        next_vp += 1
        return v

    clauses_p: list[list[int]] = []
    for u in free_vars:
        clauses_p.append([var_map_p[(u, c)] for c in range(1, k + 1)])
        # AMO is mandatory in relaxed mode so each position picks exactly one color.
        for c1 in range(1, k + 1):
            for c2 in range(c1 + 1, k + 1):
                clauses_p.append([-var_map_p[(u, c1)], -var_map_p[(u, c2)]])

    relax_lits: list[int] = []

    if triples.sx.size:
        sx_f = is_free[triples.sx]
        sz_f = is_free[triples.sz]
        for idx in np.flatnonzero(sx_f & (~sz_f)).tolist():
            r = alloc_p()
            relax_lits.append(r)
            u = int(triples.sx[idx])
            col = int(c_arr[triples.sz[idx]])
            clauses_p.append([-var_map_p[(u, col)], r])
        for idx in np.flatnonzero((~sx_f) & sz_f).tolist():
            r = alloc_p()
            relax_lits.append(r)
            u = int(triples.sz[idx])
            col = int(c_arr[triples.sx[idx]])
            clauses_p.append([-var_map_p[(u, col)], r])
        for idx in np.flatnonzero(sx_f & sz_f).tolist():
            r = alloc_p()
            relax_lits.append(r)
            u = int(triples.sx[idx])
            v = int(triples.sz[idx])
            for col in range(1, k + 1):
                clauses_p.append([-var_map_p[(u, col)], -var_map_p[(v, col)], r])

    if triples.dx.size:
        idx1 = np.flatnonzero(nf == 1)
        if idx1.size:
            dx1 = triples.dx[idx1]
            dy1 = triples.dy[idx1]
            dz1 = triples.dz[idx1]
            fx1 = fx[idx1]
            fy1 = fy[idx1]
            cx1 = c_arr[dx1]
            cy1 = c_arr[dy1]
            cz1 = c_arr[dz1]
            for i in range(idx1.size):
                if fx1[i]:
                    if cy1[i] == cz1[i]:
                        r = alloc_p()
                        relax_lits.append(r)
                        clauses_p.append([-var_map_p[(int(dx1[i]), int(cy1[i]))], r])
                elif fy1[i]:
                    if cx1[i] == cz1[i]:
                        r = alloc_p()
                        relax_lits.append(r)
                        clauses_p.append([-var_map_p[(int(dy1[i]), int(cx1[i]))], r])
                else:
                    if cx1[i] == cy1[i]:
                        r = alloc_p()
                        relax_lits.append(r)
                        clauses_p.append([-var_map_p[(int(dz1[i]), int(cx1[i]))], r])

        idx2 = np.flatnonzero(nf == 2)
        if idx2.size:
            dx2 = triples.dx[idx2]
            dy2 = triples.dy[idx2]
            dz2 = triples.dz[idx2]
            fx2 = fx[idx2]
            fy2 = fy[idx2]
            cx2 = c_arr[dx2]
            cy2 = c_arr[dy2]
            cz2 = c_arr[dz2]
            for i in range(idx2.size):
                r = alloc_p()
                relax_lits.append(r)
                if not fx2[i]:
                    u, v, col = int(dy2[i]), int(dz2[i]), int(cx2[i])
                elif not fy2[i]:
                    u, v, col = int(dx2[i]), int(dz2[i]), int(cy2[i])
                else:
                    u, v, col = int(dx2[i]), int(dy2[i]), int(cz2[i])
                clauses_p.append([-var_map_p[(u, col)], -var_map_p[(v, col)], r])

        idx3 = np.flatnonzero(nf == 3)
        if idx3.size:
            for i in idx3.tolist():
                r = alloc_p()
                relax_lits.append(r)
                a, b, c_pos = int(triples.dx[i]), int(triples.dy[i]), int(triples.dz[i])
                for col in range(1, k + 1):
                    clauses_p.append([-var_map_p[(a, col)], -var_map_p[(b, col)], -var_map_p[(c_pos, col)], r])

    clauses_p.extend(encode_sinz_atmost(relax_lits, max_conflicts_target, alloc_p))
    num_vars_p = next_vp - 1
    prep_time = time.monotonic() - t0
    solve_res = solve_clauses(num_vars_p, clauses_p, solver=solver, timeout_sec=timeout_sec, seed=seed)

    out_p: dict[str, Any] = {
        "status": solve_res["status"],
        "prep_time_sec": round(prep_time, 5),
        "wall_time_sec": round(float(solve_res["wall_time_sec"]), 4),
        "solver_time_sec": solve_res.get("solver_time_sec"),
        "num_vars": num_vars_p,
        "num_clauses": len(clauses_p),
        "decisions": solve_res.get("decisions"),
        "conflicts": solve_res.get("conflicts"),
        "propagations": solve_res.get("propagations"),
        "free_count": len(free_vars),
        "relaxed_target": max_conflicts_target,
        "relax_vars": len(relax_lits),
    }
    if solve_res["status"] == "SAT":
        true_vars = solve_res["true_vars"]
        cand = list(coloring)
        for u in free_vars:
            chosen = next(col for col in range(1, k + 1) if var_map_p[(u, col)] in true_vars)
            cand[u - 1] = chosen
        out_p["coloring"] = cand
    return out_p


def repair_coloring(
    input_path: Path | str,
    *,
    colors: int | None = None,
    expected_n: int | None = None,
    window: int = 140,
    neigh_mode: str = "sumgraph",
    pal_mod: int | None = None,
    attempts: int = 10,
    timeout_sec: float = 10.0,
    total_timeout_sec: float | None = None,
    solver: str = "kissat",
    seed_rng: int = 1,
    allow_partial: bool = False,
    unit_empty_check: bool = True,
    amo: bool = True,
    out_prefix: Path | None = None,
    save_on_zero: bool = True,
) -> dict[str, Any]:
    """Run multi-attempt LNS-SAT repair loop on an input coloring."""
    in_path = Path(input_path)
    orig_coloring, meta = load_coloring(in_path, max_colors=colors, expected_n=expected_n)
    k = infer_colors(orig_coloring, explicit_k=colors, meta=meta)
    n = len(orig_coloring)
    eff_pal_mod = (n + 1) if pal_mod is None else pal_mod

    triples = TripleIndex(n)
    work_coloring = list(orig_coloring)
    c_arr = np.asarray([0] + work_coloring, dtype=np.int32)
    conflicts = triples.find_conflicts(c_arr)
    init_conf_count = len(conflicts)

    if init_conf_count == 0:
        save_res = None
        if save_on_zero and out_prefix is not None:
            save_res = save_coloring_checkpoint(
                out_prefix,
                work_coloring,
                k=k,
                conflicts=0,
                meta={"strategy": "lns_repair_noop", "source": str(in_path)},
                verify_if_zero=True,
            )
        return {
            "repaired": True,
            "input_path": str(in_path),
            "n": n,
            "colors": k,
            "initial_conflicts": 0,
            "final_conflicts": 0,
            "attempts_used": 0,
            "hamming_from_input": 0,
            "saved": save_res,
            "world_record_candidate": bool(n >= 539 and k == 6),
            "attempt_logs": [],
        }

    rng = random.Random(seed_rng)
    t_loop_start = time.monotonic()
    attempt_logs: list[dict[str, Any]] = []
    cur_conf_count = init_conf_count
    solved = False

    for att in range(1, attempts + 1):
        if total_timeout_sec is not None and (time.monotonic() - t_loop_start) >= total_timeout_sec:
            break

        mode_att = NEIGH_MODES[(att - 1) % len(NEIGH_MODES)] if neigh_mode in ("cycle", "auto") else neigh_mode
        # Vary window slightly on retries if exact same size got stuck.
        w_att = window if att == 1 else min(n, max(len(conflicts) * 3, window + ((att - 1) % 3) * 15))
        free_vars = select_free_window(
            triples,
            work_coloring,
            conflicts,
            k=k,
            window=w_att,
            mode=mode_att,
            pal_mod=eff_pal_mod,
            rng=rng,
            attempt_idx=att - 1,
        )

        # Step A: Always try exact 0-conflict solve first.
        res = build_and_solve_lns_window(
            triples,
            work_coloring,
            k=k,
            free_vars=free_vars,
            solver=solver,
            timeout_sec=timeout_sec,
            seed=seed_rng + att,
            amo=amo,
            unit_empty_check=unit_empty_check,
            max_conflicts_target=0,
        )
        log_entry: dict[str, Any] = {
            "attempt": att,
            "mode": mode_att,
            "target_conflicts": 0,
            "start_conflicts": cur_conf_count,
            **{key: v for key, v in res.items() if key != "coloring"},
        }

        if res["status"] == "SAT":
            cand = res["coloring"]
            new_confs = triples.find_conflicts(np.asarray([0] + cand, dtype=np.int32))
            log_entry["after_conflicts"] = len(new_confs)
            attempt_logs.append(log_entry)
            if len(new_confs) == 0:
                work_coloring = cand
                conflicts = new_confs
                cur_conf_count = 0
                solved = True
                break
            raise RuntimeError(f"0-conflict LNS solve returned {len(new_confs)} conflicts!")

        attempt_logs.append(log_entry)

        # Step B: If --allow-partial and cur_conf_count >= 2, attempt monotone descent c -> c-1.
        if allow_partial and cur_conf_count >= 2:
            if total_timeout_sec is not None and (time.monotonic() - t_loop_start) >= total_timeout_sec:
                break
            # Keep partial relaxation window manageable (<= 160) so Sinz clauses stay nimble.
            partial_free = free_vars if len(free_vars) <= 160 else select_free_window(
                triples,
                work_coloring,
                conflicts,
                k=k,
                window=min(150, window),
                mode=mode_att,
                pal_mod=eff_pal_mod,
                rng=rng,
                attempt_idx=att,
            )
            res_p = build_and_solve_lns_window(
                triples,
                work_coloring,
                k=k,
                free_vars=partial_free,
                solver=solver,
                timeout_sec=timeout_sec,
                seed=seed_rng + 1000 + att,
                amo=True,
                unit_empty_check=False,
                max_conflicts_target=cur_conf_count - 1,
            )
            log_p: dict[str, Any] = {
                "attempt": att,
                "mode": f"{mode_att}:partial",
                "target_conflicts": cur_conf_count - 1,
                "start_conflicts": cur_conf_count,
                **{key: v for key, v in res_p.items() if key != "coloring"},
            }
            if res_p["status"] == "SAT":
                cand_p = res_p["coloring"]
                new_confs_p = triples.find_conflicts(np.asarray([0] + cand_p, dtype=np.int32))
                log_p["after_conflicts"] = len(new_confs_p)
                attempt_logs.append(log_p)
                if len(new_confs_p) < cur_conf_count:
                    work_coloring = cand_p
                    conflicts = new_confs_p
                    cur_conf_count = len(new_confs_p)
                    if cur_conf_count == 0:
                        solved = True
                        break
            else:
                attempt_logs.append(log_p)

    h_diff = hamming_distance(orig_coloring, work_coloring)
    save_res = None
    if solved and save_on_zero:
        if out_prefix is None:
            stem = in_path.stem
            target_prefix = CHECKPOINTS_DIR / f"sat_lns_{stem}_n{n}_k{k}_s{seed_rng}"
        else:
            target_prefix = Path(out_prefix)
        meta_save = {
            "strategy": f"lns_repair:{neigh_mode}",
            "source": str(in_path),
            "solver": solver,
            "window": window,
            "attempts_used": len(attempt_logs),
            "initial_conflicts": init_conf_count,
            "hamming_from_input": h_diff,
            "seed_rng": seed_rng,
        }
        save_res = save_coloring_checkpoint(
            target_prefix,
            work_coloring,
            k=k,
            conflicts=0,
            meta=meta_save,
            verify_if_zero=True,
        )

    return {
        "repaired": solved,
        "input_path": str(in_path),
        "n": n,
        "colors": k,
        "initial_conflicts": init_conf_count,
        "final_conflicts": cur_conf_count,
        "attempts_used": len(attempt_logs),
        "hamming_from_input": h_diff,
        "total_wall_time_sec": round(time.monotonic() - t_loop_start, 4),
        "saved": save_res,
        "world_record_candidate": bool(solved and n >= 539 and k == 6),
        "attempt_logs": attempt_logs,
        "coloring": work_coloring if solved else None,
    }


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="LNS-SAT repairer for near-valid Schur colorings (sum-graph neighborhoods + CNF simplification)."
    )
    p.add_argument("input_path", type=Path, help="Path to input .txt or .json coloring")
    p.add_argument("--colors", "-k", type=int, default=None, help="Number of colors K (default: inferred)")
    p.add_argument("--expected-n", type=int, default=None, help="Require exact length N")
    p.add_argument("--window", "-W", type=int, default=140, help="Free variable window size (default: 140)")
    p.add_argument(
        "--neigh-mode",
        choices=[*NEIGH_MODES, "cycle", "auto"],
        default="sumgraph",
        help="Neighborhood selection strategy (default: sumgraph)",
    )
    p.add_argument("--pal-mod", type=int, default=None, help="Palindromic mirror modulus M (default: N+1)")
    p.add_argument("--attempts", "-A", type=int, default=10, help="Max repair attempts (default: 10)")
    p.add_argument("--timeout", "-T", type=float, default=10.0, help="Per-attempt solver timeout in seconds (default: 10)")
    p.add_argument("--total-timeout", type=float, default=None, help="Overall wall-clock cap in seconds")
    p.add_argument(
        "--solver",
        choices=["kissat", "kissat_sat", "cadical", "cadical_sat", "cadical195", "cadical300", "kissat404"],
        default="kissat",
        help="SAT solver backend (default: kissat)",
    )
    p.add_argument("--seed-rng", "-R", type=int, default=1, help="RNG seed (default: 1)")
    p.add_argument(
        "--allow-partial",
        action="store_true",
        help="Enable monotone descent c -> c-1 via Sinz relaxation when 0-conflict fails",
    )
    p.add_argument(
        "--no-unit-empty-check",
        action="store_true",
        help="Disable pre-solve empty-domain check and unit propagation",
    )
    p.add_argument("--no-amo", action="store_true", help="Omit pairwise AMO clauses in exact mode")
    p.add_argument("--out-prefix", type=Path, default=None, help="Output prefix for repaired 0-conflict checkpoint")
    p.add_argument("--no-save", action="store_true", help="Do not write checkpoint files on repair")
    p.add_argument("--json-only", action="store_true", help="Print compact JSON output")
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    res = repair_coloring(
        args.input_path,
        colors=args.colors,
        expected_n=args.expected_n,
        window=args.window,
        neigh_mode=args.neigh_mode,
        pal_mod=args.pal_mod,
        attempts=args.attempts,
        timeout_sec=args.timeout,
        total_timeout_sec=args.total_timeout,
        solver=args.solver,
        seed_rng=args.seed_rng,
        allow_partial=args.allow_partial,
        unit_empty_check=not args.no_unit_empty_check,
        amo=not args.no_amo,
        out_prefix=args.out_prefix,
        save_on_zero=not args.no_save,
    )

    printable = {k: v for k, v in res.items() if k != "coloring"}
    if args.json_only:
        print(json.dumps(printable))
    else:
        if res.get("world_record_candidate"):
            print("!!! WORLD RECORD CANDIDATE REPAIRED TO 0 CONFLICTS AND DOUBLE-VERIFIED !!!")
        print(json.dumps(printable, indent=2))
    return 0 if res["repaired"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
