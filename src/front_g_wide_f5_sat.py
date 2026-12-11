#!/usr/bin/env python3
"""Front G-A (12 Cores, Phase 4G-GECE): Sweet-Spot Family F5 SAT ([3.10..3.48] -> [3.48..3.65])
with Strict 2:1:1 Wave Round-Robin (G1:G2:G3), Smart Tier-2 Budgets, Race-Safe Live Ingestion & Infinite Refresh.

Key Calibrations (Phase 4G-GECE):
  - Sweet-Spot Gate:
      * Band 1: 3.10 <= avg_dom <= 3.48 (rejects <= 3.09 exhausted in 4F and > 3.48 timeout-prone in Band 1).
      * Band 2: 3.48 <  avg_dom <= 3.65 (hard ceiling 3.65 overnight — ZERO > 3.65 runs!).
  - Strict 2:1:1 Round-Robin (G1 : G2 : G3) in BOTH Tier 1 AND Tier 2 — ZERO wave starvation!
      * Live-ingested 4g basins inject G1_LIVE to FRONT of G1 queue and G2_LIVE to FRONT of G2 queue.
      * Every 12-slot Tier-1 cycle runs 6 G1 (+LIVE), 3 G2 (+LIVE), 3 G3!
      * Tier-2 pulls survivors in persistent 2:1:1 round-robin across wave buckets, ALWAYS choosing smallest avg_dom first!
  - Smart Tier-2 12c PaInleSS Budgets:
      * 3.10 .. 3.32 -> 15 min (900s)
      * 3.32 .. 3.48 -> 22 min (1320s)
      * 3.48 .. 3.65 -> 28 min (1680s)
  - Infinite Zero-Idle Overnight Loop (NO 426v CnC rollover!): cycles Band 1 -> Band 2 -> Band 1 with fresh seeds + live 4g basins.
  - Preserves all prior logs/phase4g/front_g_a_*.jsonl; writes new logs to front_g_night_*.jsonl (run_tag="4g_night").
  - Race-condition-safe live checkpoint reader (try/except + mtime settle + strict len==539).
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import itertools
import json
import math
import os
import random
import sys
import tempfile
import time
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from adaptive_cnc import _atomic_write_json, _now_iso
from front1_cnc_painless import solve_cnf_painless
from record_guard import check_and_record_candidate, world_record_found
from sat_common import (
    CHECKPOINTS_DIR,
    PROJECT_ROOT,
    double_verify,
    find_schur_conflicts,
    load_coloring,
    solve_cnf_file,
    write_dimacs,
)

LOG_DIR = PROJECT_ROOT / "logs" / "phase4g"
PRIOR_T1_LOG = LOG_DIR / "front_g_a_tier1.jsonl"
PRIOR_T2_LOG = LOG_DIR / "front_g_a_tier2.jsonl"
NIGHT_T1_LOG = LOG_DIR / "front_g_night_tier1.jsonl"
NIGHT_T2_LOG = LOG_DIR / "front_g_night_tier2.jsonl"
NIGHT_LIVE = LOG_DIR / "front_g_night_live.json"
EVOLVED_538_GZ = PROJECT_ROOT / "seeds" / "refs" / "Schur-Number-6" / "evolve538" / "evolved_words.txt.gz"
RUN_TAG = "4g_night"

# Three interior-triple semi-palindromic superstars at Priority 0!
SUPERSTAR_STEMS = {
    "c1_n539_4g_0cf9dff4f552aa9a",  # (149, 242, 391) pal=0.9331 @ M=540
    "c1_n539_4f_f792c5012c42401d",  # (149, 211, 360) pal=0.9554 @ M=540
    "c1_n539_4f_fe82ec44ff61a623",  # (173, 194, 367) pal=0.9554 @ M=540
}

ALL_PERMS_6: list[tuple[int, ...]] = list(itertools.permutations(range(6)))
FULL_MASK = (1 << 6) - 1  # 63 (colors 0..5)

_SCHUR_CACHE: dict[int, tuple[list[tuple[int, int]], list[tuple[int, int, int]]]] = {}
_UNIT_CACHE: dict[int, list[int]] = {}
_UNIT_IDX16_CACHE: dict[tuple[int, int], np.ndarray] = {}


def _get_schur_triples(n: int) -> tuple[list[tuple[int, int]], list[tuple[int, int, int]]]:
    if n not in _SCHUR_CACHE:
        doubles: list[tuple[int, int]] = []
        triples: list[tuple[int, int, int]] = []
        for x in range(1, n // 2 + 1):
            doubles.append((x, 2 * x))
            for y in range(x + 1, n - x + 1):
                triples.append((x, y, x + y))
        _SCHUR_CACHE[n] = (doubles, triples)
    return _SCHUR_CACHE[n]


def append_log(path: Path, entry: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(entry) + "\n")
        fh.flush()


def update_live(patch: dict[str, Any]) -> None:
    prev: dict[str, Any] = {}
    if NIGHT_LIVE.exists():
        try:
            prev = json.loads(NIGHT_LIVE.read_text(encoding="utf-8"))
        except Exception:
            prev = {}
    prev.update(patch)
    prev["run_tag"] = RUN_TAG
    prev["updated_utc"] = _now_iso()
    _atomic_write_json(NIGHT_LIVE, prev)


def tier2_budget_sec(avg_dom: float) -> float:
    """Smart Tier-2 12c PaInleSS budget: 3.10..3.32 -> 15m, 3.32..3.48 -> 22m, 3.48..3.65 -> 28m."""
    if avg_dom <= 3.32:
        return 900.0   # 15 min
    if avg_dom <= 3.48:
        return 1320.0  # 22 min
    return 1680.0      # 28 min (Band 2: 3.48..3.65)


# =============================================================================
# 1. Palindrome Axis, Exact Z_M^* Dedup, Rotation & 6! Exact Alignment
# =============================================================================

def best_pal_axis(arr0: np.ndarray, moduli: tuple[int, ...] = (539, 540, 541, 542, 543)) -> tuple[int, float]:
    n = len(arr0)
    best_m, best_r = moduli[0], -1.0
    for m in moduli:
        lo = max(1, m - n)
        hi = min(n, (m - 1) // 2)
        if hi < lo:
            continue
        xs = np.arange(lo - 1, hi, dtype=np.int32)
        ys = (m - 1) - xs - 1
        r = float(np.mean(arr0[xs] == arr0[ys]))
        if r > best_r:
            best_r, best_m = r, m
    return best_m, best_r


def max_first_color(arr0: np.ndarray) -> int:
    seen = {}
    for idx, c in enumerate(arr0.tolist(), start=1):
        if c not in seen:
            seen[c] = idx
            if len(seen) == 6:
                break
    return max(seen.values()) if len(seen) == 6 else 9999


def canonicalize_colors_bytes(seq: np.ndarray) -> bytes:
    mp = [-1] * 7
    mp[6] = 6
    nxt = 0
    out = bytearray(len(seq))
    for i, c in enumerate(seq.tolist()):
        v = mp[c]
        if v < 0:
            v = nxt
            mp[c] = v
            nxt += 1
        out[i] = v
    return bytes(out)


def get_units(m: int) -> list[int]:
    if m not in _UNIT_CACHE:
        _UNIT_CACHE[m] = [u for u in range(1, m) if math.gcd(u, m) == 1]
    return _UNIT_CACHE[m]


def zm_orbit_signature(arr0: np.ndarray, m: int) -> bytes:
    n = len(arr0)
    units = get_units(m)
    padded = np.full(m, 6, dtype=np.uint8)
    lim = min(n, m - 1)
    padded[1 : lim + 1] = arr0[:lim]

    key = (m, n)
    if key not in _UNIT_IDX16_CACHE:
        u_arr = np.asarray(units, dtype=np.int32)[:, None]
        xs16 = np.arange(1, 17, dtype=np.int32)[None, :]
        _UNIT_IDX16_CACHE[key] = (u_arr * xs16) % m
    mat16 = padded[_UNIT_IDX16_CACHE[key]]

    best_pref: bytes | None = None
    best_us: list[int] = []
    for row_idx in range(len(units)):
        pref = canonicalize_colors_bytes(mat16[row_idx])
        if best_pref is None or pref < best_pref:
            best_pref = pref
            best_us = [units[row_idx]]
        elif pref == best_pref:
            best_us.append(units[row_idx])

    xs_full = np.arange(1, n + 1, dtype=np.int32)
    best_full: bytes | None = None
    for u in best_us:
        cand = canonicalize_colors_bytes(padded[(u * xs_full) % m])
        if best_full is None or cand < best_full:
            best_full = cand
    assert best_full is not None
    return hashlib.blake2b(best_full, digest_size=16).digest()


def rotate_unit(arr0: np.ndarray, m: int, u: int, target_n: int) -> np.ndarray:
    n = len(arr0)
    padded = np.full(m, 6, dtype=np.uint8)
    lim = min(n, m - 1)
    padded[1 : lim + 1] = arr0[:lim]
    xs = np.arange(1, target_n + 1, dtype=np.int32)
    return padded[(u * xs) % m]


def align_colors_exact(ref0: np.ndarray, col0: np.ndarray) -> tuple[np.ndarray, float]:
    n = min(len(ref0), len(col0))
    r, c = ref0[:n], col0[:n]
    valid = (r < 6) & (c < 6)
    tot = int(np.sum(valid))
    if tot == 0:
        return col0.copy(), 0.0
    rv = r[valid].astype(np.int32)
    cv = c[valid].astype(np.int32)
    counts = np.bincount(rv * 6 + cv, minlength=36).reshape(6, 6).tolist()

    best_score = -1
    best_perm = ALL_PERMS_6[0]
    for p in ALL_PERMS_6:
        s = (
            counts[0][p[0]]
            + counts[1][p[1]]
            + counts[2][p[2]]
            + counts[3][p[3]]
            + counts[4][p[4]]
            + counts[5][p[5]]
        )
        if s > best_score:
            best_score = s
            best_perm = p

    inv_map = np.full(7, 6, dtype=np.uint8)
    for ref_c, col_c in enumerate(best_perm):
        inv_map[col_c] = ref_c
    return inv_map[col0], best_score / float(tot)


# =============================================================================
# 2. Sweet-Spot Domain Gate (Band 1: [3.10..3.48], Band 2: [3.48..3.65])
# =============================================================================

def build_sweetspot_domains(
    aligned_cols: list[np.ndarray],
    target_n: int,
    conflict_nodes: set[int] | None = None,
    forced_wildcards: set[int] | None = None,
    min_avg_dom: float = 3.10,
    max_avg_dom: float = 3.48,
    max_extra_wc: int = 56,
    always_open_conflicts: bool = True,
    target_avg_hint: float | None = None,
) -> tuple[list[int] | None, float, int]:
    """Build 1-indexed bitmasks dom[1..target_n] strictly inside [min_avg_dom .. max_avg_dom]."""
    dom = [0] * (target_n + 1)
    for col in aligned_cols:
        clen = len(col)
        for x in range(1, target_n + 1):
            if x <= clen:
                c = int(col[x - 1])
                if c < 6:
                    dom[x] |= 1 << c
                else:
                    dom[x] = FULL_MASK
            else:
                dom[x] = FULL_MASK

    wc_count = 0
    if always_open_conflicts and conflict_nodes:
        for u in conflict_nodes:
            if 1 <= u <= target_n and dom[u] != FULL_MASK:
                dom[u] = FULL_MASK
                wc_count += 1

    if forced_wildcards:
        for x in forced_wildcards:
            if 1 <= x <= target_n and dom[x] != FULL_MASK:
                dom[x] = FULL_MASK
                wc_count += 1

    def _avg_dom() -> float:
        return sum(int(dom[x]).bit_count() for x in range(1, target_n + 1)) / float(target_n)

    avg = _avg_dom()
    if avg > max_avg_dom:
        return None, avg, wc_count

    goal = min(max_avg_dom - 0.01, target_avg_hint if target_avg_hint is not None else (min_avg_dom + 0.04))
    if avg < goal and max_extra_wc > 0:
        priority_nodes: list[int] = []
        seen_p: set[int] = set()

        def _add(u: int) -> None:
            if 1 <= u <= target_n and u not in seen_p:
                seen_p.add(u)
                priority_nodes.append(u)

        if conflict_nodes:
            for u in sorted(conflict_nodes):
                _add(u)
            for u in sorted(conflict_nodes):
                for nb in (u - 1, u + 1, 2 * u, u // 2, target_n + 1 - u):
                    _add(nb)
        mid = target_n // 2 + 1
        _add(mid)
        for u in (1, 2, 3, 4, 5, 6, 180, 360):
            _add(u)
        for d in range(1, 18):
            _add(mid - d)
            _add(mid + d)
        for u in range(target_n, max(0, target_n - 12), -1):
            _add(u)
        for d in range(18, 36):
            _add(mid - d)
            _add(mid + d)

        added = 0
        for u in priority_nodes:
            if avg >= goal or added >= max_extra_wc:
                break
            if dom[u] != FULL_MASK:
                prev = dom[u]
                dom[u] = FULL_MASK
                new_avg = _avg_dom()
                if new_avg > max_avg_dom:
                    dom[u] = prev
                    break
                wc_count += 1
                added += 1
                avg = new_avg

    if avg < min_avg_dom or avg > max_avg_dom:
        return None, avg, wc_count
    if any(dom[x] == 0 for x in range(1, target_n + 1)):
        return None, avg, wc_count
    return dom, avg, wc_count


# =============================================================================
# 3. Domain-Restricted Non-Modular Schur CNF Builder & Decoder (--no-amo)
# =============================================================================

def build_f5_domain_cnf(dom_masks: list[int], target_n: int) -> dict[str, Any]:
    var_map: list[list[int]] = [[0] * 6 for _ in range(target_n + 1)]
    next_var = 1
    clauses: list[tuple[int, ...]] = []

    for x in range(1, target_n + 1):
        m = dom_masks[x]
        if m == 0:
            return {"trivial_unsat": True}
        alo: list[int] = []
        for c in range(6):
            if (m >> c) & 1:
                var_map[x][c] = next_var
                alo.append(next_var)
                next_var += 1
        clauses.append(tuple(alo))

    doubles, triples = _get_schur_triples(target_n)
    for x, z in doubles:
        cm = dom_masks[x] & dom_masks[z]
        if not cm:
            continue
        vx, vz = var_map[x], var_map[z]
        for c in range(6):
            if (cm >> c) & 1:
                clauses.append((-vx[c], -vz[c]))

    for x, y, z in triples:
        cm = dom_masks[x] & dom_masks[y] & dom_masks[z]
        if not cm:
            continue
        vx, vy, vz = var_map[x], var_map[y], var_map[z]
        for c in range(6):
            if (cm >> c) & 1:
                clauses.append((-vx[c], -vy[c], -vz[c]))

    num_vars = next_var - 1
    avg_dom = sum(int(dom_masks[x]).bit_count() for x in range(1, target_n + 1)) / float(target_n)
    return {
        "trivial_unsat": False,
        "target_n": target_n,
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "avg_dom": avg_dom,
        "var_map": var_map,
        "clauses": clauses,
    }


def decode_f5_model(true_vars: set[int], var_map: list[list[int]], target_n: int) -> list[int]:
    col: list[int] = []
    for x in range(1, target_n + 1):
        chosen = 0
        vx = var_map[x]
        for c in range(6):
            v = vx[c]
            if v > 0 and v in true_vars:
                chosen = c + 1
                break
        if chosen == 0:
            raise ValueError(f"Decoded no color for x={x}")
        col.append(chosen)
    return col


def domain_hash(dom_masks: list[int], target_n: int) -> str:
    return hashlib.sha256(bytes(dom_masks[1 : target_n + 1])).hexdigest()[:20]


# =============================================================================
# 4. Race-Safe Ancestor Pool Loading (Priority Stars First + Z_M^* Dedup)
# =============================================================================

@dataclass
class BasinRecord:
    uid: str
    source: str
    n: int
    arr0: np.ndarray
    priority: int  # 0 = 3 interior-triple superstars + live 4g, 1 = 4g/4f/4e Soft-Melt, 2 = 4d/4c/r3-8, 3 = 4b, 4 = 538
    best_m: int
    best_pal: float
    max_q: int
    conflicts: list[tuple[int, int, int, int]] = field(default_factory=list)
    conf_nodes: set[int] = field(default_factory=set)
    is_non2x: bool = False


def load_539_c1_ancestors(
    seen_paths: set[str],
    existing_orbits: set[bytes],
    live_mode: bool = False,
) -> tuple[list[BasinRecord], dict[str, int]]:
    """Race-condition-safe loader: handles half-written files gracefully (try/except + mtime settle + len==539)."""
    try:
        all_files = sorted(CHECKPOINTS_DIR.glob("c1_n539_*.txt"))
    except Exception:
        return [], {"scanned": 0, "valid_c1": 0, "zm_dedup_dropped": 0, "new_ancestors": 0}

    def _file_prio(p: Path) -> tuple[int, float]:
        name, stem = p.name, p.stem
        try:
            mtime = -p.stat().st_mtime
        except OSError:
            mtime = 0.0
        if stem in SUPERSTAR_STEMS:
            return (0, mtime)
        if "_4g_" in name:
            return (1, mtime)
        if "_4f_" in name:
            return (2, mtime)
        if "_4e_" in name:
            return (3, mtime)
        if "_4d_" in name or "_4c_" in name:
            return (4, mtime)
        if "_r" in name:
            return (5, mtime)
        return (6, mtime)

    all_files.sort(key=_file_prio)
    stats = {"scanned": 0, "valid_c1": 0, "zm_dedup_dropped": 0, "new_ancestors": 0, "skipped_race": 0}
    ancestors: list[BasinRecord] = []
    now_t = time.time()

    for p in all_files:
        sp = str(p)
        if sp in seen_paths:
            continue
        # Race guard: skip files modified < 0.5s ago during live polling (retry safely next cycle!)
        try:
            st = p.stat()
            if live_mode and (now_t - st.st_mtime) < 0.5:
                stats["skipped_race"] += 1
                continue
            if st.st_size < 1000:
                stats["skipped_race"] += 1
                continue
        except OSError:
            stats["skipped_race"] += 1
            continue

        try:
            col, _ = load_coloring(p, max_colors=6, expected_n=539)
            if len(col) != 539:
                stats["skipped_race"] += 1
                continue
        except Exception:
            # Do NOT add to seen_paths if potentially mid-write during live polling
            if not live_mode:
                seen_paths.add(sp)
            stats["skipped_race"] += 1
            continue

        seen_paths.add(sp)
        stats["scanned"] += 1
        try:
            confs = find_schur_conflicts(col)
        except Exception:
            continue
        if len(confs) != 1:
            continue
        stats["valid_c1"] += 1
        arr0 = np.asarray([c - 1 for c in col], dtype=np.uint8)
        best_m, best_pal = best_pal_axis(arr0, (539, 540, 541, 542, 543))
        sig_best = zm_orbit_signature(arr0, best_m)
        sig_540 = zm_orbit_signature(arr0, 540) if best_m != 540 else sig_best
        if sig_best in existing_orbits or sig_540 in existing_orbits:
            stats["zm_dedup_dropped"] += 1
            continue
        existing_orbits.add(sig_best)
        existing_orbits.add(sig_540)

        x, y, z, _ = confs[0]
        is_non2x = (x != y)
        name, stem = p.name, p.stem
        if stem in SUPERSTAR_STEMS or (live_mode and "_4g_" in name):
            prio = 0
        elif "_4g_" in name or "_4f_" in name or "_4e_" in name:
            prio = 1
        elif "_4d_" in name or "_4c_" in name or "_r" in name:
            prio = 2
        else:
            prio = 3

        ancestors.append(
            BasinRecord(
                uid=stem, source=name, n=539, arr0=arr0, priority=prio,
                best_m=best_m, best_pal=best_pal, max_q=max_first_color(arr0),
                conflicts=confs, conf_nodes={x, y, z}, is_non2x=is_non2x,
            )
        )
        stats["new_ancestors"] += 1
    return ancestors, stats


def load_538_c0_ancestors(max_diverse: int = 84) -> tuple[list[BasinRecord], dict[str, int]]:
    raw_items: list[tuple[str, np.ndarray]] = []
    for cname in ("s6_538.txt", "s6_538_b.txt", "s6_538_ev_nonpal.txt", "s6_538_ev_maxdist.txt", "s6_538_ev_q40.txt"):
        p = PROJECT_ROOT / "seeds" / cname
        if p.exists():
            col, _ = load_coloring(p, max_colors=6, expected_n=538)
            raw_items.append((p.stem, np.asarray([c - 1 for c in col], dtype=np.uint8)))

    if EVOLVED_538_GZ.exists():
        with gzip.open(EVOLVED_538_GZ, "rt", encoding="utf-8") as fh:
            for line in fh:
                if not line or line.startswith("#"):
                    continue
                parts = line.split()
                if len(parts) >= 3 and int(parts[1]) == 538 and len(parts[2]) == 538:
                    arr0 = np.fromiter((ord(ch) - 48 for ch in parts[2]), dtype=np.uint8, count=538)
                    if arr0.max() < 6:
                        raw_items.append((parts[0], arr0))

    orbits: set[bytes] = set()
    unique: list[BasinRecord] = []
    for uid, arr0 in raw_items:
        sig = zm_orbit_signature(arr0, 539)
        if sig in orbits:
            continue
        orbits.add(sig)
        bm, bp = best_pal_axis(arr0, (539, 540, 541))
        unique.append(
            BasinRecord(uid=uid, source=uid, n=538, arr0=arr0, priority=4, best_m=bm, best_pal=bp, max_q=max_first_color(arr0))
        )

    if len(unique) <= max_diverse:
        selected = unique
    else:
        selected = [unique[0]]
        remaining = unique[1:]
        max_ov = [align_colors_exact(selected[0].arr0, r.arr0)[1] for r in remaining]
        while len(selected) < max_diverse and remaining:
            best_idx = min(range(len(remaining)), key=lambda i: max_ov[i])
            picked = remaining.pop(best_idx)
            max_ov.pop(best_idx)
            selected.append(picked)
            for i, r in enumerate(remaining):
                ov = align_colors_exact(picked.arr0, r.arr0)[1]
                if ov > max_ov[i]:
                    max_ov[i] = ov

    return selected, {"raw_538_loaded": len(raw_items), "zm539_unique": len(unique), "selected_diverse_core": len(selected)}


def select_diverse_539_core(all_539: list[BasinRecord], max_core: int = 128) -> list[BasinRecord]:
    must_keep = [b for b in all_539 if b.priority <= 2]
    rest = [b for b in all_539 if b.priority > 2]
    must_keep.sort(key=lambda b: (b.priority, 0 if b.is_non2x else 1, -b.best_pal))

    selected = list(must_keep)
    if rest and len(selected) < max_core:
        rng = random.Random(407999)
        by_conf: dict[tuple[int, int], BasinRecord] = {}
        for b in rest:
            ck = (b.conflicts[0][0], b.conflicts[0][1])
            if ck not in by_conf or b.best_pal > by_conf[ck].best_pal:
                by_conf[ck] = b
        pool = list(by_conf.values())
        if len(pool) < 180:
            extra = [b for b in rest if b not in pool]
            rng.shuffle(extra)
            pool.extend(extra[: max(0, 220 - len(pool))])
        else:
            rng.shuffle(pool)
            pool = pool[:240]

        if not selected and pool:
            selected.append(pool.pop(0))
        max_ov = [max(align_colors_exact(s.arr0, r.arr0)[1] for s in selected[:16]) for r in pool]
        while len(selected) < max_core and pool:
            idx = min(range(len(pool)), key=lambda i: max_ov[i])
            picked = pool.pop(idx)
            max_ov.pop(idx)
            if len(selected) == 0 or align_colors_exact(selected[-1].arr0, picked.arr0)[1] < 0.92:
                selected.append(picked)
                for i, r in enumerate(pool):
                    ov = align_colors_exact(picked.arr0, r.arr0)[1]
                    if ov > max_ov[i]:
                        max_ov[i] = ov
    return selected


# =============================================================================
# 5. Sweet-Spot Wave Generators (Band 1 [3.10..3.48], Band 2 [3.48..3.65])
# =============================================================================

@dataclass
class WideF5Candidate:
    cid: str
    wave_group: str  # "G1", "G2", or "G3" (used for strict 2:1:1 round-robin!)
    wave: str        # "G1", "G1_LIVE", "G2", "G2_LIVE", "G3", "G1_B2", ...
    band: int        # 1 = [3.10..3.48], 2 = [3.48..3.65]
    target_n: int
    dom_masks: list[int]
    dom_hash: str
    avg_dom: float
    wildcards: int
    parents: list[str]
    meta: dict[str, Any]


def band_bounds(band: int) -> tuple[float, float]:
    return (3.10, 3.48) if band == 1 else (3.4801, 3.65)


def make_g1_candidate(
    basins: list[BasinRecord],
    seen_hashes: set[str],
    wave_label: str,
    band: int,
    rng: random.Random,
) -> WideF5Candidate | None:
    min_ad, max_ad = band_bounds(band)
    ref = basins[0]
    aligned = [ref.arr0]
    overlaps: list[float] = []
    conf_nodes = set(ref.conf_nodes)
    for b in basins[1:]:
        al, ov = align_colors_exact(ref.arr0, b.arr0)
        aligned.append(al)
        overlaps.append(round(ov, 4))
        conf_nodes.update(b.conf_nodes)

    hint = rng.uniform(min_ad + 0.02, max_ad - 0.02)
    dom, avg, wc = build_sweetspot_domains(
        aligned, target_n=539, conflict_nodes=conf_nodes,
        min_avg_dom=min_ad, max_avg_dom=max_ad, max_extra_wc=56,
        always_open_conflicts=True, target_avg_hint=hint,
    )
    if dom is None:
        return None
    dh = domain_hash(dom, 539)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return WideF5Candidate(
        cid=f"{wave_label}_{dh[:10]}", wave_group="G1", wave=wave_label, band=band,
        target_n=539, dom_masks=dom, dom_hash=dh, avg_dom=round(avg, 4), wildcards=wc,
        parents=[b.uid for b in basins],
        meta={
            "k_parents": len(basins), "overlaps": overlaps,
            "confs": [b.conflicts[0][:3] for b in basins if b.conflicts],
            "pals": [round(b.best_pal, 4) for b in basins],
            "non2x_cnt": sum(1 for b in basins if b.is_non2x),
            "star_cnt": sum(1 for b in basins if b.priority == 0),
        },
    )


def make_g2_candidates_for_parent(
    parent: BasinRecord,
    target_n: int,
    seen_hashes: set[str],
    band: int,
    max_per_parent: int = 18,
    wave_label: str = "G2",
    moduli: tuple[int, ...] = (539, 540, 541, 542, 543),
    rng: random.Random | None = None,
) -> list[WideF5Candidate]:
    min_ad, max_ad = band_bounds(band)
    rgen = rng or random.Random((hash(parent.uid) ^ (band * 7919)) & 0xFFFFFFFF)
    out: list[WideF5Candidate] = []
    base = np.full(target_n, 6, dtype=np.uint8)
    base[: min(parent.n, target_n)] = parent.arr0[: min(parent.n, target_n)]

    mod_order = list(moduli)
    if parent.best_m in mod_order:
        mod_order.remove(parent.best_m)
        mod_order.insert(0, parent.best_m)

    # k=4 (+ targeted wildcards) lands cleanly in [3.10..3.48]; k=5 lands cleanly in [3.35..3.65]!
    k_choices = (4, 4, 5) if band == 1 else (5, 5, 4)
    for m in mod_order:
        if len(out) >= max_per_parent:
            break
        units = [u for u in get_units(m) if u != 1 and u != m - 1]
        rgen.shuffle(units)
        good_rots: list[tuple[int, np.ndarray, float]] = []
        for u in units[:90]:
            rot = rotate_unit(parent.arr0, m, u, target_n)
            al, ov = align_colors_exact(base, rot)
            if 0.16 <= ov <= 0.72:
                good_rots.append((u, al, ov))
            if len(good_rots) >= 22:
                break
        if len(good_rots) < 3:
            continue
        good_rots.sort(key=lambda t: abs(t[2] - (0.34 if band == 1 else 0.25)))

        tries = 0
        while len(out) < max_per_parent and tries < 80:
            tries += 1
            k = rgen.choice(k_choices)
            if len(good_rots) < k - 1:
                continue
            picks = rgen.sample(good_rots[: min(18, len(good_rots))], k - 1)
            cols = [base] + [p[1] for p in picks]
            hint = rgen.uniform(min_ad + 0.02, max_ad - 0.02)
            dom, avg, wc = build_sweetspot_domains(
                cols, target_n=target_n, conflict_nodes=parent.conf_nodes,
                min_avg_dom=min_ad, max_avg_dom=max_ad, max_extra_wc=56,
                always_open_conflicts=True, target_avg_hint=hint,
            )
            if dom is None:
                continue
            dh = domain_hash(dom, target_n)
            if dh in seen_hashes:
                continue
            seen_hashes.add(dh)
            out.append(
                WideF5Candidate(
                    cid=f"{wave_label}_M{m}_{dh[:10]}", wave_group="G2", wave=wave_label, band=band,
                    target_n=target_n, dom_masks=dom, dom_hash=dh, avg_dom=round(avg, 4), wildcards=wc,
                    parents=[parent.uid],
                    meta={"M": m, "k_rot": k, "units": [1] + [p[0] for p in picks], "overlaps": [round(p[2], 4) for p in picks]},
                )
            )
    return out


def make_g3_candidate(
    sols538: list[BasinRecord],
    target_n: int,
    seen_hashes: set[str],
    rng: random.Random,
    wave_label: str,
    band: int,
) -> WideF5Candidate | None:
    min_ad, max_ad = band_bounds(band)
    ref = sols538[0]
    aligned = [ref.arr0]
    overlaps: list[float] = []
    rot_used: list[int] = [1]
    units_539 = get_units(539)

    # Rotate 1..2 copies mod 539 so 4..5 diverse N=538 solutions hit [3.10..3.65] cleanly!
    n_rot = 2 if (band == 2 or len(sols538) >= 5) else 1
    for idx, b in enumerate(sols538[1:], start=1):
        arr = b.arr0
        u_used = 1
        if idx >= len(sols538) - n_rot:
            u_used = rng.choice(units_539[1:-1])
            arr = rotate_unit(b.arr0, 539, u_used, 538)
        al, ov = align_colors_exact(ref.arr0, arr)
        aligned.append(al)
        overlaps.append(round(ov, 4))
        rot_used.append(u_used)

    wc_set = set(range(525, target_n + 1)) | set(range(262, 279)) | set(range(1, 7))
    hint = rng.uniform(min_ad + 0.02, max_ad - 0.02)
    dom, avg, wc = build_sweetspot_domains(
        aligned, target_n=target_n, forced_wildcards=wc_set,
        min_avg_dom=min_ad, max_avg_dom=max_ad, max_extra_wc=48,
        always_open_conflicts=False, target_avg_hint=hint,
    )
    if dom is None:
        return None
    dh = domain_hash(dom, target_n)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return WideF5Candidate(
        cid=f"{wave_label}_{dh[:10]}", wave_group="G3", wave=wave_label, band=band,
        target_n=target_n, dom_masks=dom, dom_hash=dh, avg_dom=round(avg, 4), wildcards=wc,
        parents=[b.uid for b in sols538],
        meta={"k_parents": len(sols538), "units_539": rot_used, "overlaps": overlaps},
    )


def generate_sweetspot_batch(
    core_539: list[BasinRecord],
    core_538: list[BasinRecord],
    seen_hashes: set[str],
    band: int,
    seed: int,
    n_g1: int = 240,
    n_g2: int = 120,
    n_g3: int = 120,
) -> tuple[list[WideF5Candidate], list[WideF5Candidate], list[WideF5Candidate]]:
    """Generate balanced 2:1:1 batch strictly inside Band 1 [3.10..3.48] or Band 2 [3.48..3.65]."""
    rng = random.Random(seed)
    sfx = "" if band == 1 else "_B2"
    stars = [b for b in core_539 if b.priority == 0]
    soft_melt = [b for b in core_539 if b.priority <= 1]
    top_539 = [b for b in core_539 if b.priority <= 2]

    # --- WAVE G1 (k=4 + targeted wildcards OR k=5 disjoint-conflict unions) ---
    q_g1: list[WideF5Candidate] = []
    k_g1_opts = (4, 4, 5) if band == 1 else (5, 5, 4)
    for anchor_pool, quota in ((stars, n_g1 // 3), (soft_melt, (2 * n_g1) // 3), (core_539, n_g1)):
        if not anchor_pool:
            continue
        tries = 0
        while len(q_g1) < quota and tries < quota * 24:
            tries += 1
            k = rng.choice(k_g1_opts)
            chosen = [rng.choice(anchor_pool)]
            sub_tries = 0
            while len(chosen) < k and sub_tries < 35:
                sub_tries += 1
                src_p = soft_melt if (len(chosen) == 1 and soft_melt and rng.random() < 0.65) else core_539
                cand_b = rng.choice(src_p)
                if any(cand_b.uid == u.uid or (cand_b.conf_nodes & u.conf_nodes) for u in chosen):
                    continue
                chosen.append(cand_b)
            if len(chosen) == k:
                c = make_g1_candidate(chosen, seen_hashes, wave_label=f"G1{sfx}", band=band, rng=rng)
                if c is not None:
                    q_g1.append(c)
    # Sort G1: smallest avg_dom first within star/non2x priority!
    q_g1.sort(key=lambda c: (round(c.avg_dom, 2), -c.meta.get("star_cnt", 0), -c.meta.get("non2x_cnt", 0)))

    # --- WAVE G2 (Unit-Multiplier Rotations) ---
    q_g2: list[WideF5Candidate] = []
    g2_parents = list(stars) + [b for b in soft_melt if b not in stars] + [b for b in top_539 if b not in soft_melt][:12] + core_538[:12]
    for p in g2_parents:
        if len(q_g2) >= n_g2:
            break
        lim = 14 if p.priority == 0 else (8 if p.priority == 1 else 6)
        q_g2.extend(make_g2_candidates_for_parent(p, 539, seen_hashes, band=band, max_per_parent=lim, wave_label=f"G2{sfx}", rng=rng))
    q_g2.sort(key=lambda c: c.avg_dom)

    # --- WAVE G3 (N=538 Cross-Extension Unions) ---
    q_g3: list[WideF5Candidate] = []
    k_g3_opts = (4, 5) if band == 1 else (5, 5)
    if len(core_538) >= 5:
        tries = 0
        while len(q_g3) < n_g3 and tries < n_g3 * 24:
            tries += 1
            k = rng.choice(k_g3_opts)
            c = make_g3_candidate(rng.sample(core_538, k), 539, seen_hashes, rng, wave_label=f"G3{sfx}", band=band)
            if c is not None:
                q_g3.append(c)
    q_g3.sort(key=lambda c: c.avg_dom)

    return q_g1, q_g2, q_g3


# =============================================================================
# 6. Tier-1 Worker (Single CaDiCaL/Kissat 180s Subprocess)
# =============================================================================

def _tier1_solve_worker(task: dict[str, Any]) -> dict[str, Any]:
    dom_masks = task["dom_masks"]
    target_n = int(task["target_n"])
    solver = str(task["solver"])
    timeout_sec = float(task["timeout_sec"])
    seed = int(task["seed"])

    t0 = time.monotonic()
    meta = build_f5_domain_cnf(dom_masks, target_n)
    if meta.get("trivial_unsat"):
        return {
            "run_tag": RUN_TAG, "cid": task["cid"], "wave_group": task["wave_group"], "wave": task["wave"],
            "band": task["band"], "dom_hash": task["dom_hash"], "avg_dom": task["avg_dom"],
            "wildcards": task["wildcards"], "parents": task["parents"], "meta": task["meta"],
            "solver": solver, "status": "UNSAT", "trivial": True,
            "num_vars": 0, "num_clauses": 0, "conflicts": 0,
            "wall_sec": round(time.monotonic() - t0, 4), "coloring": None,
        }

    with tempfile.TemporaryDirectory(prefix="wf5n_t1_") as td:
        cnf_path = Path(td) / "wf5n.cnf"
        write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])
        res = solve_cnf_file(cnf_path, solver=solver, timeout_sec=timeout_sec, seed=seed)

    coloring = decode_f5_model(res["true_vars"], meta["var_map"], target_n) if res["status"] == "SAT" else None
    return {
        "run_tag": RUN_TAG, "cid": task["cid"], "wave_group": task["wave_group"], "wave": task["wave"],
        "band": task["band"], "dom_hash": task["dom_hash"], "avg_dom": task["avg_dom"],
        "wildcards": task["wildcards"], "parents": task["parents"], "meta": task["meta"],
        "solver": solver, "status": res["status"], "trivial": False,
        "num_vars": meta["num_vars"], "num_clauses": meta["num_clauses"],
        "conflicts": res.get("conflicts"), "decisions": res.get("decisions"),
        "wall_sec": round(time.monotonic() - t0, 3), "coloring": coloring,
    }


# =============================================================================
# 7. Fast Overnight Verification (--verify-night): Gate [3.10..3.48] + 2:1:1 Balance
# =============================================================================

def verify_night() -> int:
    t0 = time.monotonic()
    print("[NIGHT-VERIFY] Checking sweet-spot gate [3.10..3.48], Band 2 [3.48..3.65], >3.65 block & 2:1:1 balance...", flush=True)

    # 1. Strict gate checks
    d_lo, a_lo, _ = build_sweetspot_domains([np.full(539, c, dtype=np.uint8) for c in range(2)], 539, min_avg_dom=3.10, max_avg_dom=3.48, max_extra_wc=0)
    assert d_lo is None and a_lo < 3.10
    d_hi1, a_hi1, _ = build_sweetspot_domains([np.full(539, c, dtype=np.uint8) for c in range(4)], 539, min_avg_dom=3.10, max_avg_dom=3.48, max_extra_wc=0)
    assert d_hi1 is None and a_hi1 > 3.48
    d_hi2, a_hi2, _ = build_sweetspot_domains([np.full(539, c, dtype=np.uint8) for c in range(4)], 539, min_avg_dom=3.4801, max_avg_dom=3.65, max_extra_wc=0)
    assert d_hi2 is None and a_hi2 > 3.65
    assert tier2_budget_sec(3.20) == 900.0 and tier2_budget_sec(3.40) == 1320.0 and tier2_budget_sec(3.55) == 1680.0
    print(f"  Gate OK: <3.10 REJECT, >3.48(B1) REJECT, >3.65(B2) REJECT | Tier-2 budgets: 15m/22m/28m OK!", flush=True)

    # 2. Load 1009+ pool & verify 3 superstars + all 3 waves populate Band 1 [3.10..3.48]!
    seen_p: set[str] = set()
    orbits: set[bytes] = set()
    all_539, st539 = load_539_c1_ancestors(seen_p, orbits)
    core_539 = select_diverse_539_core(all_539, max_core=80)
    core_538, st538 = load_538_c0_ancestors(max_diverse=36)
    stars = [b.uid for b in core_539 if b.priority == 0]
    assert len(stars) == 3, f"Expected 3 superstars, got {stars}"

    qg1, qg2, qg3 = generate_sweetspot_batch(core_539, core_538, set(), band=1, seed=202612, n_g1=48, n_g2=24, n_g3=24)
    assert len(qg1) >= 24 and len(qg2) >= 12 and len(qg3) >= 12, f"Insufficient wave counts: G1={len(qg1)} G2={len(qg2)} G3={len(qg3)}"
    for name, q in (("G1", qg1), ("G2", qg2), ("G3", qg3)):
        ads = [c.avg_dom for c in q]
        assert min(ads) >= 3.10 and max(ads) <= 3.48, f"{name} out of Band 1: {min(ads)}..{max(ads)}"
        print(f"  Band 1 {name}: count={len(q)} avg_dom={min(ads):.4f}..{max(ads):.4f}", flush=True)

    # 3. Verify exact 2:1:1 round-robin pull yields 6 G1, 3 G2, 3 G3 in first 12 slots!
    rr = ["G1", "G1", "G2", "G3"]
    qs = {"G1": list(qg1), "G2": list(qg2), "G3": list(qg3)}
    picked = [qs[rr[i % 4]].pop(0).wave_group for i in range(12)]
    cnts = {k: picked.count(k) for k in ("G1", "G2", "G3")}
    assert cnts == {"G1": 6, "G2": 3, "G3": 3}, f"2:1:1 mismatch: {cnts}"

    # 4. Also check Band 2 [3.48..3.65] populates cleanly
    b2_g1, b2_g2, b2_g3 = generate_sweetspot_batch(core_539, core_538, set(), band=2, seed=202699, n_g1=24, n_g2=12, n_g3=12)
    assert b2_g1 and b2_g2 and b2_g3
    b2_ads = [c.avg_dom for c in (b2_g1 + b2_g2 + b2_g3)]
    assert min(b2_ads) > 3.48 and max(b2_ads) <= 3.65
    print(
        f"  Band 2 OK: G1={len(b2_g1)} G2={len(b2_g2)} G3={len(b2_g3)} avg_dom={min(b2_ads):.4f}..{max(b2_ads):.4f} | "
        f"2:1:1 first-12={cnts} | stars={stars} | elapsed={time.monotonic()-t0:.2f}s",
        flush=True,
    )
    print("PASS_4G_NIGHT_VERIFY", flush=True)
    return 0


# =============================================================================
# 8. Main Overnight 2-Tier Loop (Strict 2:1:1 Round-Robin + Infinite Refresh)
# =============================================================================

def run_tier2_painless(
    survivors_to_run: list[WideF5Candidate],
    cpus: int,
    tier2_results: list[dict[str, Any]],
    summary_state: dict[str, Any],
) -> bool:
    for idx, cand in enumerate(survivors_to_run):
        if world_record_found():
            return True
        meta = build_f5_domain_cnf(cand.dom_masks, cand.target_n)
        if meta.get("trivial_unsat"):
            continue
        t_budget = tier2_budget_sec(cand.avg_dom)
        mix = "kc" if (idx % 2 == 0) else "kcl"
        summary_state["active_stage"] = f"GN_TIER2_B{cand.band}_12C_PAINLESS_{cand.cid}"
        summary_state["active_tier2"] = {
            "cid": cand.cid, "wave_group": cand.wave_group, "wave": cand.wave, "band": cand.band,
            "avg_dom": cand.avg_dom, "wildcards": cand.wildcards,
            "num_vars": meta["num_vars"], "num_clauses": meta["num_clauses"],
            "parents": cand.parents, "cpus": cpus, "mix": mix,
            "timeout_sec": round(t_budget, 1), "started_utc": _now_iso(),
        }
        update_live(summary_state)
        print(
            f"[FrontG-Night][Tier2 B{cand.band}] START 12c PaInleSS {cand.cid} grp={cand.wave_group}({cand.wave}) "
            f"avg_dom={cand.avg_dom} vars={meta['num_vars']} cls={meta['num_clauses']} mix={mix} t={t_budget/60:.0f}m",
            flush=True,
        )
        with tempfile.TemporaryDirectory(prefix="wf5n_t2_") as td:
            cnf = Path(td) / "wf5n_t2.cnf"
            write_dimacs(cnf, meta["num_vars"], meta["clauses"])
            res = solve_cnf_painless(cnf, cpus=cpus, timeout_sec=t_budget, solver_mix=mix)

        entry = {
            "run_tag": RUN_TAG, "cid": cand.cid, "wave_group": cand.wave_group, "wave": cand.wave,
            "band": cand.band, "dom_hash": cand.dom_hash, "avg_dom": cand.avg_dom, "wildcards": cand.wildcards,
            "parents": cand.parents, "meta": cand.meta,
            "num_vars": meta["num_vars"], "num_clauses": meta["num_clauses"],
            "cpus": cpus, "mix": mix, "timeout_sec": round(t_budget, 1),
            "status": res["status"], "wall_sec": res["wall_sec"], "ts": time.time(),
        }
        if res["status"] == "SAT":
            col = decode_f5_model(res["true_vars"], meta["var_map"], cand.target_n)
            rec = check_and_record_candidate(col, k=6, source=f"front_gn_tier2_{cand.cid}", meta=entry)
            entry["record"] = rec
            append_log(NIGHT_T2_LOG, entry)
            tier2_results.append(entry)
            summary_state["active_stage"] = "RECORD_FOUND"
            summary_state["active_tier2"] = None
            summary_state["tier2_results"] = tier2_results[-20:]
            update_live(summary_state)
            print(f"[FrontG-Night][Tier2] !!! WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)
            return True

        print(f"[FrontG-Night][Tier2 B{cand.band}] DONE {cand.cid}: {res['status']} wall={res['wall_sec']}s", flush=True)
        append_log(NIGHT_T2_LOG, entry)
        tier2_results.append(entry)
        summary_state["active_tier2"] = None
        summary_state["tier2_done"] = len(tier2_results)
        summary_state["tier2_unsat"] = sum(1 for r in tier2_results if r["status"] == "UNSAT")
        summary_state["tier2_timeout"] = sum(1 for r in tier2_results if r["status"] == "TIMEOUT")
        summary_state["tier2_by_group"] = {
            g: sum(1 for r in tier2_results if r.get("wave_group") == g) for g in ("G1", "G2", "G3")
        }
        summary_state["tier2_results"] = tier2_results[-20:]
        update_live(summary_state)
    return False


def main() -> int:
    ap = argparse.ArgumentParser(description="Front G-Night (12c): Sweet-Spot Family F5 SAT [3.10..3.48]->[3.48..3.65], 2:1:1 RR")
    ap.add_argument("--cpus", type=int, default=12)
    ap.add_argument("--tier1-timeout", type=float, default=180.0, help="Tier-1 timeout (default 180s)")
    ap.add_argument("--verify-night", action="store_true")
    args = ap.parse_args()

    if args.verify_night:
        return verify_night()

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    cpus = args.cpus

    # Load prior 4G hashes so we never repeat earlier runs, while keeping night stats clean in front_g_night_*.jsonl!
    seen_dom_hashes: set[str] = set()
    tier2_done_hashes: set[str] = set()
    for p in (PRIOR_T1_LOG, NIGHT_T1_LOG):
        if p.exists():
            for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
                if line.strip():
                    try:
                        seen_dom_hashes.add(json.loads(line)["dom_hash"])
                    except Exception:
                        pass
    for p in (PRIOR_T2_LOG, NIGHT_T2_LOG):
        if p.exists():
            for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
                if line.strip():
                    try:
                        tier2_done_hashes.add(json.loads(line)["dom_hash"])
                    except Exception:
                        pass

    tier1_counts = {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0}
    group_counts = {g: {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0} for g in ("G1", "G2", "G3")}
    wave_counts: dict[str, dict[str, int]] = {}
    avg_dom_min, avg_dom_max = 99.0, 0.0
    if NIGHT_T1_LOG.exists():
        for line in NIGHT_T1_LOG.read_text(encoding="utf-8", errors="replace").splitlines():
            if not line.strip():
                continue
            try:
                r = json.loads(line)
                st = r["status"]
                tier1_counts["total"] += 1
                tier1_counts[st] = tier1_counts.get(st, 0) + 1
                wg = r.get("wave_group", "G1")
                if wg in group_counts:
                    group_counts[wg]["total"] += 1
                    group_counts[wg][st] = group_counts[wg].get(st, 0) + 1
                w = r.get("wave", wg)
                wc = wave_counts.setdefault(w, {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0})
                wc["total"] += 1
                wc[st] = wc.get(st, 0) + 1
                ad = float(r.get("avg_dom", 0.0))
                if ad > 0:
                    avg_dom_min = min(avg_dom_min, ad)
                    avg_dom_max = max(avg_dom_max, ad)
            except Exception:
                pass

    tier2_results: list[dict[str, Any]] = []
    if NIGHT_T2_LOG.exists():
        for line in NIGHT_T2_LOG.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.strip():
                try:
                    tier2_results.append(json.loads(line))
                except Exception:
                    pass

    print("[FrontG-Night] Loading Z_M^* ancestor pools (1009+ N=539 c=1 + 1026 N=538 c=0)...", flush=True)
    seen_539_paths: set[str] = set()
    orbits_539: set[bytes] = set()
    all_539, st539 = load_539_c1_ancestors(seen_539_paths, orbits_539, live_mode=False)
    core_539 = select_diverse_539_core(all_539, max_core=128)
    core_538, st538 = load_538_c0_ancestors(max_diverse=84)

    active_band = 1
    band_cycle = 1
    rng = random.Random(int(time.time()) ^ 407999)
    q_g1, q_g2, q_g3 = generate_sweetspot_batch(core_539, core_538, seen_dom_hashes, band=1, seed=49001, n_g1=240, n_g2=120, n_g3=120)
    queues: dict[str, list[WideF5Candidate]] = {"G1": q_g1, "G2": q_g2, "G3": q_g3}
    surv_buckets: dict[str, list[WideF5Candidate]] = {"G1": [], "G2": [], "G3": []}

    rr_pattern = ["G1", "G1", "G2", "G3"]  # Strict 2:1:1 round-robin!
    t1_rr_idx = 0
    t2_rr_idx = 0
    live_ingested_4g = 0
    task_seq = tier1_counts["total"]
    recent_t1: list[dict[str, Any]] = []

    print(
        f"[FrontG-Night] READY! Band 1 [3.10..3.48] (Band 2 [3.48..3.65], >3.65 OFF) | "
        f"539_pool={st539} (core={len(core_539)}, stars={sum(1 for b in core_539 if b.priority==0)}) | "
        f"538_pool={st538} | queues: G1={len(q_g1)} G2={len(q_g2)} G3={len(q_g3)}",
        flush=True,
    )

    summary_state: dict[str, Any] = {
        "active_stage": "GN_TIER1_B1_12W_SWEEP",
        "active_band": active_band,
        "band_cycle": band_cycle,
        "pool_539_stats": st539,
        "pool_538_stats": st538,
        "core_539_count": len(core_539),
        "live_ingested_4g_basins": 0,
        "queues_remaining": {g: len(queues[g]) for g in ("G1", "G2", "G3")},
        "tier1_counts": tier1_counts,
        "group_counts": group_counts,
        "wave_counts": wave_counts,
        "avg_dom_range": [round(avg_dom_min, 4) if avg_dom_min < 90 else None, round(avg_dom_max, 4) if avg_dom_max > 0 else None],
        "survivors_by_group": {"G1": 0, "G2": 0, "G3": 0},
        "tier2_done": len(tier2_results),
        "tier2_unsat": sum(1 for r in tier2_results if r["status"] == "UNSAT"),
        "tier2_timeout": sum(1 for r in tier2_results if r["status"] == "TIMEOUT"),
        "tier2_by_group": {g: sum(1 for r in tier2_results if r.get("wave_group") == g) for g in ("G1", "G2", "G3")},
        "active_tier2": None,
        "tier2_results": tier2_results[-15:],
        "recent_tier1": [],
    }
    update_live(summary_state)

    def refresh_live_basins() -> None:
        nonlocal live_ingested_4g
        new_539, _ = load_539_c1_ancestors(seen_539_paths, orbits_539, live_mode=True)
        if not new_539:
            return
        for nb in new_539:
            all_539.insert(0, nb)
            core_539.insert(0, nb)
            if len(core_539) > 160:
                core_539.pop()
            live_ingested_4g += 1
            partners = [b for b in core_539[1:] if not (nb.conf_nodes & b.conf_nodes)]
            g1_new: list[WideF5Candidate] = []
            k_opts = (4, 4, 5) if active_band == 1 else (5, 5, 4)
            for _ in range(60):
                if len(g1_new) >= 12:
                    break
                k = rng.choice(k_opts)
                chosen = [nb]
                for _t in range(25):
                    if len(chosen) >= k:
                        break
                    cb = rng.choice(partners[:50] if len(chosen) < 3 else partners)
                    if any(cb.uid == u.uid or (cb.conf_nodes & u.conf_nodes) for u in chosen):
                        continue
                    chosen.append(cb)
                if len(chosen) == k:
                    c = make_g1_candidate(chosen, seen_dom_hashes, wave_label="G1_LIVE", band=active_band, rng=rng)
                    if c is not None:
                        g1_new.append(c)
            g2_new = make_g2_candidates_for_parent(
                nb, 539, seen_dom_hashes, band=active_band, max_per_parent=8, wave_label="G2_LIVE", rng=rng
            )
            # Inject to FRONT of their respective wave queues (so 2:1:1 round-robin stays 100% balanced!)
            if g1_new:
                g1_new.sort(key=lambda c: c.avg_dom)
                queues["G1"] = g1_new + queues["G1"]
            if g2_new:
                g2_new.sort(key=lambda c: c.avg_dom)
                queues["G2"] = g2_new + queues["G2"]
            print(
                f"[FrontG-Night][LIVE_INGEST] {nb.source} pal={nb.best_pal:.4f}(M={nb.best_m}) "
                f"conf={nb.conflicts[0][:3]} -> +G1_LIVE={len(g1_new)}, +G2_LIVE={len(g2_new)} (B{active_band})",
                flush=True,
            )

    def ensure_queues_filled() -> None:
        nonlocal active_band, band_cycle
        # If ANY wave queue runs empty, refill all empty queues (and rotate Band 1 <-> Band 2 when all 3 finish!)
        if not any(queues.values()):
            active_band = 2 if active_band == 1 else 1
            band_cycle += 1
            print(
                f"[FrontG-Night][CYCLE] Switching to Band {active_band} "
                f"({'[3.10..3.48]' if active_band==1 else '[3.48..3.65]'}) Cycle #{band_cycle} (infinite overnight mode)!",
                flush=True,
            )
        if any(len(queues[g]) == 0 for g in ("G1", "G2", "G3")):
            seed_val = 50000 + band_cycle * 131 + rng.randint(1, 9999)
            ng1, ng2, ng3 = generate_sweetspot_batch(
                core_539, core_538, seen_dom_hashes, band=active_band, seed=seed_val,
                n_g1=(240 if not queues["G1"] else 0),
                n_g2=(120 if not queues["G2"] else 0),
                n_g3=(120 if not queues["G3"] else 0),
            )
            queues["G1"].extend(ng1)
            queues["G2"].extend(ng2)
            queues["G3"].extend(ng3)
            print(
                f"[FrontG-Night][REFILL B{active_band} C{band_cycle}] queues now G1={len(queues['G1'])} "
                f"G2={len(queues['G2'])} G3={len(queues['G3'])}",
                flush=True,
            )

    def pop_tier1_rr() -> WideF5Candidate | None:
        nonlocal t1_rr_idx
        ensure_queues_filled()
        for _ in range(4):
            grp = rr_pattern[t1_rr_idx % 4]
            t1_rr_idx += 1
            if queues[grp]:
                return queues[grp].pop(0)
        for grp in ("G1", "G2", "G3"):
            if queues[grp]:
                return queues[grp].pop(0)
        return None

    def pop_tier2_rr(max_take: int = 2) -> list[WideF5Candidate]:
        """Pull up to max_take survivors in strict 2:1:1 round-robin across wave buckets, smallest avg_dom first!"""
        nonlocal t2_rr_idx
        picked: list[WideF5Candidate] = []
        for g in ("G1", "G2", "G3"):
            surv_buckets[g].sort(key=lambda c: (c.avg_dom, -c.meta.get("star_cnt", 0)))
        while len(picked) < max_take and any(surv_buckets.values()):
            found = False
            for _ in range(4):
                grp = rr_pattern[t2_rr_idx % 4]
                t2_rr_idx += 1
                if surv_buckets[grp]:
                    picked.append(surv_buckets[grp].pop(0))
                    found = True
                    break
            if not found:
                break
        return picked

    last_refresh = time.monotonic()
    while not world_record_found():
        if time.monotonic() - last_refresh >= 45.0:
            refresh_live_basins()
            last_refresh = time.monotonic()

        summary_state["active_stage"] = f"GN_TIER1_B{active_band}_12W_SWEEP"
        summary_state["active_band"] = active_band
        summary_state["band_cycle"] = band_cycle
        update_live(summary_state)

        # Run a balanced Tier-1 sweep burst (minimum 12 candidates = exact 6 G1 : 3 G2 : 3 G3 before triggering Tier-2!)
        in_flight: dict[Any, WideF5Candidate] = {}
        burst_done = 0
        trigger_tier2 = False

        with ProcessPoolExecutor(max_workers=cpus) as pool:
            while len(in_flight) < cpus:
                cand = pop_tier1_rr()
                if cand is None:
                    break
                task_seq += 1
                solver = "cadical" if (task_seq % 2 == 1) else "kissat"
                fut = pool.submit(
                    _tier1_solve_worker,
                    {
                        "cid": cand.cid, "wave_group": cand.wave_group, "wave": cand.wave,
                        "band": cand.band, "target_n": cand.target_n,
                        "dom_masks": cand.dom_masks, "dom_hash": cand.dom_hash,
                        "avg_dom": cand.avg_dom, "wildcards": cand.wildcards,
                        "parents": cand.parents, "meta": cand.meta,
                        "solver": solver, "timeout_sec": args.tier1_timeout, "seed": 30000 + task_seq,
                    },
                )
                in_flight[fut] = cand

            while in_flight:
                done_futs, _ = wait(in_flight.keys(), return_when=FIRST_COMPLETED, timeout=15.0)
                if world_record_found():
                    for f in list(in_flight.keys()):
                        f.cancel()
                    return 0
                if not done_futs:
                    continue

                for fut in done_futs:
                    cand = in_flight.pop(fut)
                    try:
                        res = fut.result()
                    except Exception as exc:
                        print(f"[FrontG-Night][Tier1] ERROR {cand.cid}: {exc}", flush=True)
                        continue

                    col = res.pop("coloring", None)
                    res["ts"] = time.time()
                    st = res["status"]

                    tier1_counts["total"] += 1
                    tier1_counts[st] = tier1_counts.get(st, 0) + 1
                    gc = group_counts[cand.wave_group]
                    gc["total"] += 1
                    gc[st] = gc.get(st, 0) + 1
                    wc = wave_counts.setdefault(cand.wave, {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0})
                    wc["total"] += 1
                    wc[st] = wc.get(st, 0) + 1
                    avg_dom_min = min(avg_dom_min, cand.avg_dom)
                    avg_dom_max = max(avg_dom_max, cand.avg_dom)
                    burst_done += 1

                    if st == "SAT" and col is not None:
                        rec = check_and_record_candidate(col, k=6, source=f"front_gn_tier1_{cand.cid}", meta=res)
                        res["record"] = rec
                        append_log(NIGHT_T1_LOG, res)
                        summary_state["active_stage"] = "RECORD_FOUND"
                        summary_state["tier1_counts"] = tier1_counts
                        update_live(summary_state)
                        print(f"[FrontG-Night][Tier1] !!! WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)
                        return 0

                    append_log(NIGHT_T1_LOG, res)
                    recent_t1.append({
                        "cid": cand.cid, "grp": cand.wave_group, "wave": cand.wave, "band": cand.band,
                        "avg_dom": cand.avg_dom, "vars": res["num_vars"], "cls": res["num_clauses"],
                        "solver": res["solver"], "status": st, "wall_sec": res["wall_sec"],
                    })
                    recent_t1 = recent_t1[-25:]

                    if st == "TIMEOUT" and cand.dom_hash not in tier2_done_hashes:
                        surv_buckets[cand.wave_group].append(cand)
                        print(
                            f"[FrontG-Night][SURV {cand.wave_group} B{cand.band}] {cand.cid} ({cand.wave}) "
                            f"avg={cand.avg_dom} {res['num_vars']}v {res['solver']} survived {res['wall_sec']}s!",
                            flush=True,
                        )
                    elif tier1_counts["total"] % 6 == 0 or res["wall_sec"] >= 30.0:
                        print(
                            f"[FrontG-Night][T1 #{tier1_counts['total']} {cand.wave_group} B{cand.band}] "
                            f"{cand.cid} avg={cand.avg_dom} {res['solver']} -> {st} ({res['wall_sec']}s)",
                            flush=True,
                        )

                    if time.monotonic() - last_refresh >= 45.0:
                        refresh_live_basins()
                        last_refresh = time.monotonic()

                    tot_survs = sum(len(surv_buckets[g]) for g in ("G1", "G2", "G3"))
                    # Require >= 12 evaluations in this burst (exact 6:3:3 wave parity!) before draining into Tier 2!
                    if (burst_done >= 12 and tot_survs >= 2) or (burst_done >= 48 and tot_survs >= 1):
                        trigger_tier2 = True

                    summary_state.update({
                        "live_ingested_4g_basins": live_ingested_4g,
                        "queues_remaining": {g: len(queues[g]) for g in ("G1", "G2", "G3")},
                        "tier1_counts": tier1_counts,
                        "group_counts": group_counts,
                        "wave_counts": wave_counts,
                        "avg_dom_range": [round(avg_dom_min, 4), round(avg_dom_max, 4)],
                        "survivors_by_group": {g: len(surv_buckets[g]) for g in ("G1", "G2", "G3")},
                        "recent_tier1": recent_t1[-12:],
                    })
                    update_live(summary_state)

                    # Refill only if not draining for Tier 2 AND burst_done + len(in_flight) < 48
                    if not trigger_tier2 and not world_record_found():
                        nxt = pop_tier1_rr()
                        if nxt is not None:
                            task_seq += 1
                            solver = "cadical" if (task_seq % 2 == 1) else "kissat"
                            nfut = pool.submit(
                                _tier1_solve_worker,
                                {
                                    "cid": nxt.cid, "wave_group": nxt.wave_group, "wave": nxt.wave,
                                    "band": nxt.band, "target_n": nxt.target_n,
                                    "dom_masks": nxt.dom_masks, "dom_hash": nxt.dom_hash,
                                    "avg_dom": nxt.avg_dom, "wildcards": nxt.wildcards,
                                    "parents": nxt.parents, "meta": nxt.meta,
                                    "solver": solver, "timeout_sec": args.tier1_timeout, "seed": 30000 + task_seq,
                                },
                            )
                            in_flight[nfut] = nxt

        if trigger_tier2 and not world_record_found():
            batch_survs = pop_tier2_rr(max_take=2)
            if batch_survs:
                for s in batch_survs:
                    tier2_done_hashes.add(s.dom_hash)
                summary_state["survivors_by_group"] = {g: len(surv_buckets[g]) for g in ("G1", "G2", "G3")}
                if run_tier2_painless(batch_survs, cpus, tier2_results, summary_state):
                    return 0

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
