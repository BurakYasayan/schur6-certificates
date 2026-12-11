#!/usr/bin/env python3
"""Front I-A (12 Cores, Phase 4I): Mandatory Multi-Axis (>=3 Distinct Symmetry Axes) Cross Family F5 SAT
with Weighted 3:1:1 Round-Robin (I1_CROSS_AXIS : I2_ROT : I3_538X) + Remaining G3 H1 Cleanup (1 per 60 T1 scans).

Architecture:
  - Strict Sweet-Spot Gate:
      * Band 1: 3.10 <= avg_dom <= 3.48 (primary)
      * Band 2: 3.48 <  avg_dom <= 3.62 (secondary cycle)
      * < 3.10 and > 3.62 CLOSED; 426v/432v auto-rollover CLOSED!
  - Weighted 3:1:1 Round-Robin (60% / 20% / 20%) in BOTH Tier 1 & Tier 2:
      * I1_CROSS_AXIS (60%, weight 3): Mandatory >= 3 DISTINCT symmetry axes (M scanned over 528..590:
        M in {540..542} interior-triple stars + M in {543..553} 4h shifted basins + live M in [553..581] 4i basins),
        3..4 independent c=1 basins with PAIRWISE DISJOINT conflict triples, optimal Hungarian alignment,
        targeted 6-color wildcards on ALL parent conflict nodes!
      * I2_ROT (20%, weight 1): Strict bounds-safe unit-multiplier rotation ONLY on M in {539..543}
        (SKIP_COLOR=6 for y==0 or y>len(c)) over new 4i/4h stars & top N=538 c=0 solutions!
      * I3_538X (20%, weight 1): Left-free 4i/4h basins unioned with 3..4 diverse N=538 c=0 solutions,
        opening [530..539] + conflict nodes to all 6 colors!
  - Remaining G3 H1 Cleanup (H1_G3_7eec5aff5b, H1_G3_169baed613):
      * Checks logs/phase4h/front_h_a_h1.jsonl + logs/phase4i/front_i_a_h1.jsonl and queues ONLY unfinished G3 targets.
      * Runs max 30 min (1800s) on 12c PaInleSS, STRICTLY at most 1 per 60 Tier-1 scans!
      * Once both complete, 100% of Front A runs infinite I1/I2/I3 + live 4i ingestion!
  - 2-Tier Solver:
      * Tier 1: 12x CaDiCaL/Kissat (180s) -> saves all 180s survivors
      * Tier 2: 12c PaInleSS (kc/kcl, smallest avg_dom first, 3:1:1 RR):
          3.10..3.32 -> 18m (1080s) | 3.32..3.48 -> 24m (1440s) | Band 2 (3.48..3.62) -> 28m (1680s).
"""
from __future__ import annotations

import argparse
import json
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
from front_g_wide_f5_sat import (
    FULL_MASK,
    align_colors_exact,
    build_f5_domain_cnf,
    decode_f5_model,
    domain_hash,
    get_units,
    load_538_c0_ancestors,
    max_first_color,
    zm_orbit_signature,
)
from front_h_shifted_sat import (
    INTERIOR_STARS,
    SKIP_COLOR,
    _tier1_worker,
    build_bounds_safe_domains,
    select_and_reconstruct_h1_top4 as reconstruct_h1_targets,
    rotate_unit_safe,
)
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

LOG_DIR = PROJECT_ROOT / "logs" / "phase4i"
LOG_4H_H1 = PROJECT_ROOT / "logs" / "phase4h" / "front_h_a_h1.jsonl"
IA_H1_LOG = LOG_DIR / "front_i_a_h1.jsonl"
IA_T1_LOG = LOG_DIR / "front_i_a_t1.jsonl"
IA_T2_LOG = LOG_DIR / "front_i_a_t2.jsonl"
IA_LIVE = LOG_DIR / "front_i_a_live.json"

RR_311 = ("I1_CROSS_AXIS", "I1_CROSS_AXIS", "I1_CROSS_AXIS", "I2_ROT", "I3_538X")


def append_log(path: Path, row: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(row, sort_keys=False) + "\n")


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    out: list[dict[str, Any]] = []
    for ln in path.read_text(encoding="utf-8", errors="replace").splitlines():
        if ln.strip():
            try:
                out.append(json.loads(ln))
            except Exception:
                pass
    return out


def update_live(state: dict[str, Any]) -> None:
    state["updated_utc"] = _now_iso()
    _atomic_write_json(IA_LIVE, state)


def best_mirror_axis_wide(arr0: np.ndarray, m_lo: int = 528, m_hi: int = 590) -> tuple[int, float]:
    """Scan M in [528..590] so M in [553..581] Phase 4I basins get exact axis identification."""
    n = len(arr0)
    best_m, best_p = 540, -1.0
    for m in range(m_lo, m_hi + 1):
        lo = max(1, m - n)
        hi = min(n, (m - 1) // 2)
        if lo > hi:
            continue
        xs = arr0[lo - 1 : hi]
        ys = arr0[m - hi - 1 : m - lo][::-1]
        p = float(np.mean(xs == ys))
        if p > best_p:
            best_p, best_m = p, m
    return best_m, best_p


def axis_bucket_wide(m: int) -> str:
    if m >= 553:
        return "LEFT_WIDE_553P"
    if m > 542:
        return "LEFT_MID_543_552"
    if m >= 540:
        return "MID_540_542"
    if m == 539:
        return "M539"
    return "LT539"


@dataclass
class AxisBasin:
    uid: str
    source: str
    n: int
    arr0: np.ndarray
    conflicts: list[tuple[int, int, int, int]]
    conf_nodes: set[int]
    best_m: int
    best_pal: float
    axis_bucket: str
    is_non2x: bool
    priority: int  # 0 = 4i live, 1 = 4h shifted, 2 = interior star (4f/4g), 3 = other non2x/semi, 4 = legacy


@dataclass
class ICandidate:
    cid: str
    wave_group: str  # "I1_CROSS_AXIS" | "I2_ROT" | "I3_538X"
    wave: str
    band: int        # 1 ([3.10..3.48]) | 2 ((3.48..3.62])
    target_n: int
    dom_masks: list[int]
    dom_hash: str
    avg_dom: float
    wildcards: int
    parents: list[str]
    meta: dict[str, Any] = field(default_factory=dict)


def load_multi_axis_pool(
    seen_paths: set[str],
    orbits_seen: set[str],
    live_mode: bool = False,
) -> tuple[list[AxisBasin], dict[str, int]]:
    """Race-safe loader over all checkpoints/c1_n539_*.txt scanning M in [528..590]."""
    stats = {"scanned": 0, "valid_c1": 0, "zm_dedup_dropped": 0, "new_basins": 0, "skipped_race": 0}
    out: list[AxisBasin] = []
    if live_mode:
        paths = sorted(CHECKPOINTS_DIR.glob("c1_n539_4i_*.txt"), key=lambda p: p.stat().st_mtime, reverse=True)
    else:
        paths = sorted(CHECKPOINTS_DIR.glob("c1_n539_*.txt"), key=lambda p: p.stat().st_mtime, reverse=True)

    for p in paths:
        key = str(p.resolve())
        if key in seen_paths:
            continue
        try:
            st = p.stat()
            if st.st_size < 1000:
                stats["skipped_race"] += 1
                continue
            col, _ = load_coloring(p, max_colors=6)
        except Exception:
            stats["skipped_race"] += 1
            continue
        if len(col) != 539:
            seen_paths.add(key)
            continue
        stats["scanned"] += 1
        seen_paths.add(key)

        confs = find_schur_conflicts(col)
        if len(confs) != 1:
            continue
        stats["valid_c1"] += 1
        arr0 = np.asarray(col, dtype=np.uint8) - 1
        sig = zm_orbit_signature(arr0, 539)
        if sig in orbits_seen:
            stats["zm_dedup_dropped"] += 1
            continue
        orbits_seen.add(sig)

        best_m, best_pal = best_mirror_axis_wide(arr0, 528, 590)
        is_n2 = confs[0][0] != confs[0][1]
        is_4i = "_4i_" in p.name
        is_4h = "_4h_" in p.name
        is_star = p.stem in INTERIOR_STARS
        if is_4i:
            prio = 0
        elif is_4h:
            prio = 1
        elif is_star:
            prio = 2
        elif is_n2 or (0.45 <= best_pal <= 0.995):
            prio = 3
        else:
            prio = 4
        cnodes = {confs[0][0], confs[0][1], confs[0][2]}
        out.append(
            AxisBasin(
                uid=p.stem,
                source=p.name,
                n=539,
                arr0=arr0,
                conflicts=confs,
                conf_nodes=cnodes,
                best_m=best_m,
                best_pal=best_pal,
                axis_bucket=axis_bucket_wide(best_m),
                is_non2x=is_n2,
                priority=prio,
            )
        )
        stats["new_basins"] += 1

    out.sort(key=lambda b: (b.priority, -int(b.is_non2x), -b.best_pal))
    return out, stats


def select_diverse_core_multi_axis(basins: list[AxisBasin], max_core: int = 180) -> list[AxisBasin]:
    """Keep ALL 4i + 4h + interior stars + diverse representatives across every distinct axis M!"""
    chosen: list[AxisBasin] = []
    used: set[str] = set()

    # 1. Always include ALL 4i live basins, ALL 4h shifted basins, ALL interior stars!
    for b in basins:
        if b.priority <= 2 and b.uid not in used:
            chosen.append(b)
            used.add(b.uid)

    # 2. Ensure at least 6 basins per distinct symmetry axis where available
    by_m: dict[int, list[AxisBasin]] = {}
    for b in basins:
        if b.uid not in used:
            by_m.setdefault(b.best_m, []).append(b)
    for m in sorted(by_m.keys()):
        for b in by_m[m][:6]:
            if len(chosen) >= max_core:
                break
            if b.uid not in used:
                chosen.append(b)
                used.add(b.uid)

    # 3. Fill remaining slots by priority & conflict diversity
    for b in basins:
        if len(chosen) >= max_core:
            break
        if b.uid not in used:
            chosen.append(b)
            used.add(b.uid)
    return chosen


def load_remaining_g3_h1() -> list[dict[str, Any]]:
    """Return ONLY unfinished G3 H1 targets (H1_G3_7eec5aff5b, H1_G3_169baed613) from 4H/4I logs."""
    done_cids: set[str] = set()
    for p in (LOG_4H_H1, IA_H1_LOG):
        for r in read_jsonl(p):
            if r.get("cid"):
                done_cids.add(str(r["cid"]))
    all_h1 = reconstruct_h1_targets()
    rem = [h for h in all_h1 if h.get("wave_group") == "G3" and h["cid"] not in done_cids]
    return rem


def band_bounds(band: int) -> tuple[float, float]:
    return (3.10, 3.48) if band == 1 else (3.48, 3.62)


def tier2_budget_sec(avg_dom: float, band: int) -> float:
    if band == 2 or avg_dom > 3.48:
        return 1680.0  # 28 min
    if avg_dom <= 3.32:
        return 1080.0  # 18 min
    return 1440.0      # 24 min


# =============================================================================
# Wave Generators: I1_CROSS_AXIS (>=3 Distinct Axes!), I2_ROT, I3_538X
# =============================================================================

def make_i1_cross_axis_candidate(
    basins: list[AxisBasin],
    seen_hashes: set[str],
    rng: random.Random,
    band: int = 1,
    wave_label: str = "I1_CROSS_AXIS",
) -> ICandidate | None:
    """HARD INVARIANT: >= 3 distinct symmetry axes AND pairwise disjoint conflict triples!"""
    if len(basins) < 3:
        return None
    axes = [b.best_m for b in basins]
    if len(set(axes)) < 3:
        return None
    # Verify pairwise disjoint conflict triples
    seen_nodes: set[int] = set()
    for b in basins:
        if seen_nodes & b.conf_nodes:
            return None
        seen_nodes |= b.conf_nodes

    min_avg, max_avg = band_bounds(band)
    ref = basins[0].arr0
    aligned = [ref]
    overlaps: list[float] = []
    for b in basins[1:]:
        al, ov = align_colors_exact(ref, b.arr0)
        aligned.append(al)
        overlaps.append(round(ov, 4))

    hint = rng.uniform(min_avg + 0.02, max_avg - 0.02)
    dom, avg, wc = build_bounds_safe_domains(
        aligned,
        target_n=539,
        conflict_nodes=seen_nodes,
        min_avg_dom=min_avg,
        max_avg_dom=max_avg,
        max_extra_wc=72 if band == 2 else 56,
        always_open_conflicts=True,
        target_avg_hint=hint,
    )
    if dom is None:
        return None
    if band == 1 and not (3.10 <= avg <= 3.48):
        return None
    if band == 2 and not (3.48 < avg <= 3.62):
        return None

    dh = domain_hash(dom, 539)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return ICandidate(
        cid=f"{wave_label}_B{band}_{dh[:10]}",
        wave_group="I1_CROSS_AXIS",
        wave=wave_label,
        band=band,
        target_n=539,
        dom_masks=dom,
        dom_hash=dh,
        avg_dom=round(avg, 4),
        wildcards=wc,
        parents=[b.uid for b in basins],
        meta={
            "k_parents": len(basins),
            "axes": axes,
            "n_distinct_axes": len(set(axes)),
            "buckets": [b.axis_bucket for b in basins],
            "overlaps": overlaps,
            "confs": [list(b.conflicts[0][:3]) for b in basins],
            "n_4i": sum(1 for b in basins if b.priority == 0),
            "n_4h": sum(1 for b in basins if b.priority == 1),
            "n_stars": sum(1 for b in basins if b.priority == 2),
        },
    )


def pick_i1_multi_axis_tuple(
    anchor: AxisBasin,
    by_axis: dict[int, list[AxisBasin]],
    all_axes: list[int],
    rng: random.Random,
    k: int,
) -> list[AxisBasin] | None:
    """Pick k in {3,4} basins starting at `anchor` with >= 3 DISTINCT axes and pairwise disjoint conflicts!"""
    chosen = [anchor]
    used_axes = {anchor.best_m}
    used_nodes = set(anchor.conf_nodes)
    used_uids = {anchor.uid}

    # First ensure we pick distinct axes until we have >= 3 distinct axes (or all k distinct!)
    other_axes = [m for m in all_axes if m != anchor.best_m]
    rng.shuffle(other_axes)
    # Prioritize mixing across distinct axis buckets (540..542 stars + 4h 544..553 + 4i 553..581)!
    for m in other_axes:
        if len(chosen) >= k:
            break
        cands = by_axis[m]
        if not cands:
            continue
        # Try up to 6 candidates from axis m (biased toward higher priority)
        picked = None
        for _ in range(min(6, len(cands))):
            b = cands[rng.randrange(min(len(cands), 12))] if rng.random() < 0.75 else rng.choice(cands)
            if b.uid not in used_uids and not (b.conf_nodes & used_nodes):
                picked = b
                break
        if picked is not None:
            chosen.append(picked)
            used_axes.add(picked.best_m)
            used_nodes |= picked.conf_nodes
            used_uids.add(picked.uid)

    if len(chosen) == k and len(used_axes) >= 3:
        return chosen
    return None


def make_i2_rot_candidates(
    parent_arr0: np.ndarray,
    parent_uid: str,
    conf_nodes: set[int],
    preferred_m: int,
    seen_hashes: set[str],
    rng: random.Random,
    band: int = 1,
    max_per_parent: int = 10,
    wave_label: str = "I2_ROT",
) -> list[ICandidate]:
    """Bounds-safe rotation ONLY on M in {539, 540, 541, 542, 543} (SKIP_COLOR=6 on y==0 or y>len)."""
    min_avg, max_avg = band_bounds(band)
    out: list[ICandidate] = []
    base = np.full(539, SKIP_COLOR, dtype=np.uint8)
    base[: min(len(parent_arr0), 539)] = parent_arr0[: min(len(parent_arr0), 539)]

    moduli = [539, 540, 541, 542, 543]
    if preferred_m in moduli:
        moduli.remove(preferred_m)
        moduli.insert(0, preferred_m)

    for m in moduli:
        if len(out) >= max_per_parent:
            break
        units = [u for u in get_units(m) if u != 1 and u != m - 1]
        rng.shuffle(units)
        good_rots: list[tuple[int, np.ndarray, float, int]] = []
        for u in units[:72]:
            rot, sk = rotate_unit_safe(parent_arr0, m, u, 539)
            al, ov = align_colors_exact(base, rot)
            if 0.16 <= ov <= 0.72:
                good_rots.append((u, al, ov, sk))
            if len(good_rots) >= 18:
                break
        if len(good_rots) < 3:
            continue
        good_rots.sort(key=lambda t: abs(t[2] - 0.34))

        tries = 0
        while len(out) < max_per_parent and tries < 55:
            tries += 1
            k = rng.choice((4, 4, 5)) if band == 1 else rng.choice((5, 5, 6))
            if len(good_rots) < k - 1:
                continue
            picks = rng.sample(good_rots[: min(16, len(good_rots))], k - 1)
            cols = [base] + [p[1] for p in picks]
            hint = rng.uniform(min_avg + 0.02, max_avg - 0.02)
            dom, avg, wc = build_bounds_safe_domains(
                cols,
                target_n=539,
                conflict_nodes=conf_nodes,
                min_avg_dom=min_avg,
                max_avg_dom=max_avg,
                max_extra_wc=72 if band == 2 else 56,
                always_open_conflicts=True,
                target_avg_hint=hint,
            )
            if dom is None:
                continue
            if band == 1 and not (3.10 <= avg <= 3.48):
                continue
            if band == 2 and not (3.48 < avg <= 3.62):
                continue
            dh = domain_hash(dom, 539)
            if dh in seen_hashes:
                continue
            seen_hashes.add(dh)
            out.append(
                ICandidate(
                    cid=f"{wave_label}_M{m}_B{band}_{dh[:10]}",
                    wave_group="I2_ROT",
                    wave=wave_label,
                    band=band,
                    target_n=539,
                    dom_masks=dom,
                    dom_hash=dh,
                    avg_dom=round(avg, 4),
                    wildcards=wc,
                    parents=[parent_uid],
                    meta={"M": m, "k_rot": k, "units": [1] + [p[0] for p in picks], "skipped": [p[3] for p in picks]},
                )
            )
    return out


def make_i3_538x_candidate(
    anchor_539: AxisBasin,
    sols538: list[Any],
    seen_hashes: set[str],
    rng: random.Random,
    band: int = 1,
    wave_label: str = "I3_538X",
) -> ICandidate | None:
    """Combine left-free 4i/4h basin with 3..4 diverse N=538 c=0 solutions, opening [530..539] + conflict nodes."""
    min_avg, max_avg = band_bounds(band)
    ref = anchor_539.arr0
    aligned = [ref]
    overlaps: list[float] = []
    units_539 = get_units(539)
    rot_used = [1]

    for idx, b538 in enumerate(sols538):
        u = 1
        arr = b538.arr0
        if idx >= len(sols538) - 1 and rng.random() < 0.70:
            u = rng.choice(units_539[1:-1])
            arr, _ = rotate_unit_safe(b538.arr0, 539, u, 538)
        al, ov = align_colors_exact(ref, arr)
        aligned.append(al)
        overlaps.append(round(ov, 4))
        rot_used.append(u)

    wc_set = set(range(530, 540)) | set(anchor_539.conf_nodes)
    hint = rng.uniform(min_avg + 0.02, max_avg - 0.02)
    dom, avg, wc = build_bounds_safe_domains(
        aligned,
        target_n=539,
        conflict_nodes=anchor_539.conf_nodes,
        forced_wildcards=wc_set,
        min_avg_dom=min_avg,
        max_avg_dom=max_avg,
        max_extra_wc=68 if band == 2 else 48,
        always_open_conflicts=True,
        target_avg_hint=hint,
    )
    if dom is None:
        return None
    if band == 1 and not (3.10 <= avg <= 3.48):
        return None
    if band == 2 and not (3.48 < avg <= 3.62):
        return None
    dh = domain_hash(dom, 539)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return ICandidate(
        cid=f"{wave_label}_B{band}_{dh[:10]}",
        wave_group="I3_538X",
        wave=wave_label,
        band=band,
        target_n=539,
        dom_masks=dom,
        dom_hash=dh,
        avg_dom=round(avg, 4),
        wildcards=wc,
        parents=[anchor_539.uid] + [b.uid for b in sols538],
        meta={"anchor_axis": anchor_539.best_m, "anchor_prio": anchor_539.priority, "units_539": rot_used, "overlaps": overlaps},
    )


def generate_i_batch(
    core_539: list[AxisBasin],
    core_538: list[Any],
    seen_hashes: set[str],
    seed: int,
    band: int = 1,
    n_i1: int = 180,
    n_i2: int = 60,
    n_i3: int = 60,
) -> tuple[list[ICandidate], list[ICandidate], list[ICandidate]]:
    rng = random.Random(seed)
    by_axis: dict[int, list[AxisBasin]] = {}
    for b in core_539:
        by_axis.setdefault(b.best_m, []).append(b)
    all_axes = sorted(by_axis.keys())

    fresh_anchors = [b for b in core_539 if b.priority <= 2]
    if not fresh_anchors:
        fresh_anchors = core_539

    # 1. I1_CROSS_AXIS (60%): mandatory >= 3 distinct symmetry axes!
    q_i1: list[ICandidate] = []
    if len(all_axes) >= 3 and n_i1 > 0:
        tries = 0
        while len(q_i1) < n_i1 and tries < n_i1 * 32:
            tries += 1
            anc = rng.choice(fresh_anchors)
            k = rng.choice((3, 4, 4)) if band == 1 else rng.choice((4, 4, 5))
            chosen = pick_i1_multi_axis_tuple(anc, by_axis, all_axes, rng, k=k)
            if chosen is None:
                continue
            cand = make_i1_cross_axis_candidate(chosen, seen_hashes, rng, band=band, wave_label="I1_CROSS_AXIS")
            if cand is not None:
                q_i1.append(cand)
        q_i1.sort(key=lambda c: (round(c.avg_dom, 2), -c.meta.get("n_4i", 0), -c.meta.get("n_distinct_axes", 0)))

    # 2. I2_ROT (20%): bounds-safe M in {539..543} over 4i/4h stars + top N=538 solutions!
    q_i2: list[ICandidate] = []
    if n_i2 > 0:
        rot_sources: list[tuple[np.ndarray, str, set[int], int]] = [
            (b.arr0, b.uid, b.conf_nodes, b.best_m) for b in fresh_anchors
        ]
        # Interleave top N=538 c=0 solutions too!
        for s538 in core_538[:12]:
            rot_sources.append((s538.arr0, s538.uid, set(), 539))
        rng.shuffle(rot_sources)
        for arr0, uid, cnodes, pref_m in rot_sources:
            if len(q_i2) >= n_i2:
                break
            q_i2.extend(
                make_i2_rot_candidates(
                    arr0, uid, cnodes, pref_m, seen_hashes, rng, band=band, max_per_parent=8, wave_label="I2_ROT"
                )
            )
        q_i2.sort(key=lambda c: c.avg_dom)

    # 3. I3_538X (20%): left-free 4i/4h basins + 3..4 diverse N=538 c=0 solutions
    q_i3: list[ICandidate] = []
    if n_i3 > 0 and len(core_538) >= 4:
        left_anchors = [b for b in core_539 if b.priority <= 1] or fresh_anchors
        tries = 0
        while len(q_i3) < n_i3 and tries < n_i3 * 28:
            tries += 1
            anc = rng.choice(left_anchors)
            k538 = rng.choice((3, 4)) if band == 1 else 4
            cand = make_i3_538x_candidate(anc, rng.sample(core_538, k538), seen_hashes, rng, band=band, wave_label="I3_538X")
            if cand is not None:
                q_i3.append(cand)
        q_i3.sort(key=lambda c: c.avg_dom)

    return q_i1, q_i2, q_i3


# =============================================================================
# PaInleSS 12c Runner (Shared by Tier-2 & Remaining G3 H1 Cleanup)
# =============================================================================

def run_painless_job(
    cid: str,
    wave_group: str,
    wave: str,
    band: int,
    dom_masks: list[int],
    dom_hash: str,
    avg_dom: float,
    parents: list[str],
    meta_extra: dict[str, Any],
    cpus: int,
    timeout_sec: float,
    mix: str,
    log_path: Path,
    results_list: list[dict[str, Any]],
    summary_state: dict[str, Any],
    stage_prefix: str,
) -> bool:
    if world_record_found():
        return True
    meta = build_f5_domain_cnf(dom_masks, 539)
    if meta.get("trivial_unsat"):
        return False
    n_vars = int(meta["num_vars"])
    n_clauses = int(meta["num_clauses"])
    summary_state["active_stage"] = f"{stage_prefix}_{cid}"
    summary_state["active_painless"] = {
        "cid": cid,
        "wave_group": wave_group,
        "wave": wave,
        "band": band,
        "avg_dom": avg_dom,
        "num_vars": n_vars,
        "num_clauses": n_clauses,
        "cpus": cpus,
        "mix": mix,
        "timeout_sec": round(timeout_sec, 1),
        "started_utc": _now_iso(),
    }
    update_live(summary_state)
    print(
        f"[FrontI-A][{stage_prefix}] START {cpus}c PaInleSS {cid} grp={wave_group} B{band} avg={avg_dom} "
        f"vars={n_vars} cls={n_clauses} mix={mix} t={timeout_sec/60:.0f}m",
        flush=True,
    )
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="f4i_p_") as td:
        cnf_path = Path(td) / f"{cid}.cnf"
        write_dimacs(cnf_path, n_vars, meta["clauses"])
        p_res = solve_cnf_painless(cnf_path, cpus=cpus, timeout_sec=timeout_sec, solver_mix=mix)
    wall = round(time.monotonic() - t0, 3)
    st = p_res["status"]

    rec_row: dict[str, Any] = {
        "cid": cid,
        "wave_group": wave_group,
        "wave": wave,
        "band": band,
        "dom_hash": dom_hash,
        "avg_dom": avg_dom,
        "parents": parents,
        "meta": meta_extra,
        "num_vars": n_vars,
        "num_clauses": n_clauses,
        "cpus": cpus,
        "mix": mix,
        "timeout_sec": round(timeout_sec, 1),
        "status": st,
        "wall_sec": wall,
        "ts": time.time(),
    }

    hit = False
    if st == "SAT" and p_res.get("true_vars"):
        col = decode_f5_model(p_res["true_vars"], meta["var_map"], 539)
        rec = check_and_record_candidate(col, k=6, source=f"front_ia_{stage_prefix.lower()}_{cid}", meta=rec_row)
        rec_row["record"] = rec
        if rec.get("record_found"):
            hit = True
            summary_state["active_stage"] = "RECORD_FOUND"
            print(f"[FrontI-A][{stage_prefix}] !!! DOUBLE-VERIFIED WORLD RECORD SAT HIT !!! {cid} rec={rec}", flush=True)

    append_log(log_path, rec_row)
    results_list.append(rec_row)
    summary_state["active_painless"] = None
    print(f"[FrontI-A][{stage_prefix}] DONE {cid}: {st} wall={wall}s", flush=True)
    return hit


# =============================================================================
# Selftest: PASS_4I_SELFTEST_538_C0
# =============================================================================

def run_selftest() -> int:
    t0 = time.monotonic()
    rng = random.Random(4092026)

    print("[4I-SELFTEST] 1. Loading multi-axis pool (M in 528..590) & checking >=3 distinct-axis I1_CROSS_AXIS + [3.10..3.48] gate...", flush=True)
    seen_p: set[str] = set()
    orbits: set[str] = set()
    basins, st = load_multi_axis_pool(seen_p, orbits, live_mode=False)
    core = select_diverse_core_multi_axis(basins, max_core=180)
    sols538, _ = load_538_c0_ancestors(max_diverse=40)
    distinct_axes_pool = sorted({b.best_m for b in core})
    print(f"  Loaded {len(basins)} unique basins (core={len(core)}, distinct axes={len(distinct_axes_pool)}: {distinct_axes_pool[:10]}...)", flush=True)
    if len(distinct_axes_pool) < 5:
        print("FAIL: pool needs >=5 distinct axes!", flush=True)
        return 1

    seen_h: set[str] = set()
    q1, q2, q3 = generate_i_batch(core, sols538, seen_h, seed=40901, band=1, n_i1=15, n_i2=6, n_i3=6)
    if len(q1) < 9 or len(q2) < 3 or len(q3) < 3:
        print(f"FAIL: insufficient batch sizes I1={len(q1)} I2={len(q2)} I3={len(q3)}", flush=True)
        return 1
    for c in q1:
        axes = c.meta["axes"]
        if len(set(axes)) < 3 or not (3.10 <= c.avg_dom <= 3.48):
            print(f"FAIL: I1 invariant violated on {c.cid}: axes={axes} avg={c.avg_dom}", flush=True)
            return 1
    print(f"  OK I1_CROSS_AXIS: {len(q1)} candidates ALL have >=3 distinct axes & avg_dom in [3.10..3.48]! Example axes={q1[0].meta['axes']} avg={q1[0].avg_dom}", flush=True)

    print("[4I-SELFTEST] 2. Checking exact 3:1:1 round-robin scheduling (15 pops -> 9:3:3)...", flush=True)
    qs = {"I1_CROSS_AXIS": list(q1), "I2_ROT": list(q2), "I3_538X": list(q3)}
    counts = {"I1_CROSS_AXIS": 0, "I2_ROT": 0, "I3_538X": 0}
    for i in range(15):
        g = RR_311[i % 5]
        item = qs[g].pop(0)
        counts[item.wave_group] += 1
    if counts != {"I1_CROSS_AXIS": 9, "I2_ROT": 3, "I3_538X": 3}:
        print(f"FAIL: 3:1:1 RR mismatch {counts}", flush=True)
        return 1
    print(f"  OK 3:1:1 RR EXACT: {counts}", flush=True)

    print("[4I-SELFTEST] 3. Checking remaining G3 H1 targets & bounds-safe M in {539..543} rotation...", flush=True)
    rem_g3 = load_remaining_g3_h1()
    print(f"  OK remaining G3 H1 ({len(rem_g3)}): {[h['cid'] for h in rem_g3]} (exact_hash={[h['exact_hash_match'] for h in rem_g3]})", flush=True)
    if any(not h["exact_hash_match"] for h in rem_g3):
        print("FAIL: G3 H1 exact_hash mismatch!", flush=True)
        return 1
    rot543, sk543 = rotate_unit_safe(sols538[0].arr0, 543, 17, 538)
    if sk543 <= 0 or int(np.sum(rot543 == SKIP_COLOR)) != sk543:
        print(f"FAIL: bounds-safe rot failed sk={sk543}", flush=True)
        return 1

    print("[4I-SELFTEST] 4. Testing >=3-axis Cross-Union SAT on N=538 (avg_dom in [3.10..3.48], double verify c=0)...", flush=True)
    # Anchor on a verified N=538 c=0 solution + 3 distinct-axis 539 basins sliced to 538 -> guaranteed SAT inside [3.10..3.48]!
    ref538 = sols538[0].arr0
    by_ax: dict[int, AxisBasin] = {}
    for b in core:
        if b.best_m not in by_ax:
            by_ax[b.best_m] = b
        if len(by_ax) >= 5:
            break
    picks = list(by_ax.values())[:3]
    cols = [ref538]
    for b in picks:
        al, _ = align_colors_exact(ref538, b.arr0[:538])
        cols.append(al)
    dom, avg, wc = build_bounds_safe_domains(
        cols, target_n=538, conflict_nodes=set(), min_avg_dom=3.10, max_avg_dom=3.48,
        max_extra_wc=80, always_open_conflicts=False, target_avg_hint=3.30,
    )
    if dom is None:
        print("FAIL: could not build N=538 domain in [3.10..3.48]!", flush=True)
        return 1
    res = _tier1_worker(
        {
            "cid": "I1_TEST_538",
            "wave_group": "I1_CROSS_AXIS",
            "wave": "I1_SELFTEST",
            "target_n": 538,
            "dom_masks": dom,
            "dom_hash": domain_hash(dom, 538),
            "avg_dom": round(avg, 4),
            "wildcards": wc,
            "parents": [b.uid for b in picks],
            "meta": {"axes": [b.best_m for b in picks]},
            "solver": "cadical",
            "timeout_sec": 45.0,
            "seed": 40902,
        }
    )
    if res["status"] != "SAT" or res.get("coloring") is None:
        print(f"FAIL: N=538 selftest not SAT: {res}", flush=True)
        return 1
    col538 = res["coloring"]
    if len(find_schur_conflicts(col538)) != 0:
        print("FAIL: non-zero Schur conflicts on N=538 selftest!", flush=True)
        return 1
    with tempfile.TemporaryDirectory(prefix="f4i_vfy_") as td:
        vf = Path(td) / "test538_4i.txt"
        vf.write_text(" ".join(str(c) for c in col538) + "\n", encoding="utf-8")
        dv = double_verify(vf, expected_n=538, max_colors=6, count_all=True)
        if not dv.get("ok"):
            print(f"FAIL: double_verify failed: {dv}", flush=True)
            return 1
    print(
        f"  OK N=538 Multi-Axis SAT! axes={[b.best_m for b in picks]} avg_dom={avg:.4f} vars={res['num_vars']} cls={res['num_clauses']} "
        f"wall={res['wall_sec']:.3f}s verify_c=0 (verify.py + ./src/verify PASS!)",
        flush=True,
    )
    print(f"PASS_4I_SELFTEST_538_C0 elapsed={time.monotonic()-t0:.2f}s", flush=True)
    return 0


# =============================================================================
# Main Autonomous Loop (12c, 3:1:1 RR, Band 1 [3.10..3.48] + Band 2 (3.48..3.62], NO 426v!)
# =============================================================================

def main() -> int:
    ap = argparse.ArgumentParser(description="Front I-A: Mandatory >=3-Axis Cross Family F5 SAT (3:1:1 RR)")
    ap.add_argument("--cpus", type=int, default=12)
    ap.add_argument("--tier1-timeout", type=float, default=180.0)
    ap.add_argument("--h1-timeout", type=float, default=1800.0)
    ap.add_argument("--h1-interval-t1", type=int, default=60)
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()

    if args.selftest:
        return run_selftest()

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    cpus = max(2, int(args.cpus))
    rng = random.Random(4092026)

    print("[FrontI-A] Initializing Phase 4I Multi-Axis Cross SAT (Band 1 [3.10..3.48] / Band 2 (3.48..3.62], 3:1:1 RR)...", flush=True)

    # Load prior logs for crash-safe Watchdog resume
    prev_h1 = read_jsonl(IA_H1_LOG)
    prev_t1 = read_jsonl(IA_T1_LOG)
    prev_t2 = read_jsonl(IA_T2_LOG)
    seen_dom_hashes: set[str] = {str(r["dom_hash"]) for r in prev_t1 if r.get("dom_hash")}
    t2_done_hashes: set[str] = {str(r["dom_hash"]) for r in prev_t2 if r.get("dom_hash")}

    h1_queue = load_remaining_g3_h1()
    h1_results = list(prev_h1)

    seen_539_paths: set[str] = set()
    orbits_539: set[str] = set()
    all_539, st539 = load_multi_axis_pool(seen_539_paths, orbits_539, live_mode=False)
    core_539 = select_diverse_core_multi_axis(all_539, max_core=180)
    core_538, _ = load_538_c0_ancestors(max_diverse=120)

    active_band = 1
    band_cycle = 1
    q1, q2, q3 = generate_i_batch(core_539, core_538, seen_dom_hashes, seed=70001, band=1, n_i1=180, n_i2=60, n_i3=60)
    queues: dict[str, list[ICandidate]] = {"I1_CROSS_AXIS": q1, "I2_ROT": q2, "I3_538X": q3}
    surv_buckets: dict[str, list[ICandidate]] = {"I1_CROSS_AXIS": [], "I2_ROT": [], "I3_538X": []}

    t1_counts = {"total": len(prev_t1), "UNSAT": 0, "TIMEOUT": 0, "SAT": 0}
    grp_counts: dict[str, dict[str, int]] = {
        g: {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0} for g in ("I1_CROSS_AXIS", "I2_ROT", "I3_538X")
    }
    avg_min, avg_max = 99.0, 0.0
    for r in prev_t1:
        st_v = str(r.get("status", ""))
        if st_v in t1_counts:
            t1_counts[st_v] += 1
        g = str(r.get("wave_group", "I1_CROSS_AXIS"))
        if g in grp_counts:
            grp_counts[g]["total"] += 1
            if st_v in grp_counts[g]:
                grp_counts[g][st_v] += 1
        if r.get("avg_dom"):
            avg_min = min(avg_min, float(r["avg_dom"]))
            avg_max = max(avg_max, float(r["avg_dom"]))

    t2_results = list(prev_t2)
    recent_t1: list[dict[str, Any]] = []
    live_ingested_4i = 0
    task_seq = len(prev_t1)
    t1_rr_idx = 0
    t2_rr_idx = 0
    t1_since_h1 = 0

    distinct_axes_cnt = len({b.best_m for b in core_539})
    print(
        f"[FrontI-A] READY! Unfinished G3 H1={len(h1_queue)} ({[h['cid'] for h in h1_queue]}, 1 per {args.h1_interval_t1} T1, max {args.h1_timeout/60:.0f}m) | "
        f"539_pool={st539} (core={len(core_539)}, distinct_axes={distinct_axes_cnt}) | "
        f"B1 queues: I1={len(q1)} I2={len(q2)} I3={len(q3)}",
        flush=True,
    )

    summary_state: dict[str, Any] = {
        "active_stage": "IA_INIT",
        "active_band": active_band,
        "band_cycle": band_cycle,
        "distinct_axes_core": distinct_axes_cnt,
        "h1_g3_remaining": [h["cid"] for h in h1_queue],
        "h1_g3_results": h1_results,
        "live_ingested_4i_basins": 0,
        "queues_remaining": {g: len(queues[g]) for g in ("I1_CROSS_AXIS", "I2_ROT", "I3_538X")},
        "t1_counts": t1_counts,
        "grp_counts": grp_counts,
        "avg_dom_range": [round(avg_min, 4) if avg_min < 90 else None, round(avg_max, 4) if avg_max > 0 else None],
        "survivors_by_group": {"I1_CROSS_AXIS": 0, "I2_ROT": 0, "I3_538X": 0},
        "t2_done": len(t2_results),
        "t2_unsat": sum(1 for r in t2_results if r["status"] == "UNSAT"),
        "t2_timeout": sum(1 for r in t2_results if r["status"] == "TIMEOUT"),
        "t2_results": t2_results[-15:],
        "active_painless": None,
        "recent_t1": [],
    }
    update_live(summary_state)

    def refresh_live_4i() -> None:
        nonlocal live_ingested_4i
        new_b, _ = load_multi_axis_pool(seen_539_paths, orbits_539, live_mode=True)
        if not new_b:
            return
        by_axis: dict[int, list[AxisBasin]] = {}
        for b in core_539:
            by_axis.setdefault(b.best_m, []).append(b)
        for nb in new_b:
            all_539.insert(0, nb)
            core_539.insert(0, nb)
            by_axis.setdefault(nb.best_m, []).insert(0, nb)
            if len(core_539) > 220:
                core_539.pop()
            live_ingested_4i += 1
            all_axes = sorted(by_axis.keys())

            # 1. Inject >=3-distinct-axis I1_CROSS_AXIS_LIVE straight to front of I1_CROSS_AXIS!
            c_new: list[ICandidate] = []
            for _ in range(70):
                if len(c_new) >= 15:
                    break
                k = rng.choice((3, 4, 4))
                chosen = pick_i1_multi_axis_tuple(nb, by_axis, all_axes, rng, k=k)
                if chosen is None:
                    continue
                cand = make_i1_cross_axis_candidate(chosen, seen_dom_hashes, rng, band=1, wave_label="I1_CROSS_LIVE")
                if cand is not None:
                    c_new.append(cand)
            if c_new:
                c_new.sort(key=lambda c: c.avg_dom)
                queues["I1_CROSS_AXIS"] = c_new + queues["I1_CROSS_AXIS"]

            # 2. Inject bounds-safe I2_ROT_LIVE to front of I2_ROT!
            r_new = make_i2_rot_candidates(
                nb.arr0, nb.uid, nb.conf_nodes, nb.best_m, seen_dom_hashes, rng, band=1, max_per_parent=5, wave_label="I2_ROT_LIVE"
            )
            if r_new:
                r_new.sort(key=lambda c: c.avg_dom)
                queues["I2_ROT"] = r_new + queues["I2_ROT"]

            # 3. Inject I3_538X_LIVE to front of I3_538X!
            x_new: list[ICandidate] = []
            if len(core_538) >= 4:
                for _ in range(18):
                    if len(x_new) >= 5:
                        break
                    cand = make_i3_538x_candidate(nb, rng.sample(core_538, rng.choice((3, 4))), seen_dom_hashes, rng, band=1, wave_label="I3_538X_LIVE")
                    if cand is not None:
                        x_new.append(cand)
            if x_new:
                x_new.sort(key=lambda c: c.avg_dom)
                queues["I3_538X"] = x_new + queues["I3_538X"]

            print(
                f"[FrontI-A][LIVE_4I] {nb.source} M={nb.best_m}({nb.axis_bucket}) pal={nb.best_pal:.4f} "
                f"conf={nb.conflicts[0][:3]} -> +I1={len(c_new)} +I2={len(r_new)} +I3={len(x_new)}",
                flush=True,
            )
        summary_state["distinct_axes_core"] = len({b.best_m for b in core_539})

    def ensure_queues() -> None:
        nonlocal active_band, band_cycle
        if any(len(queues[g]) == 0 for g in ("I1_CROSS_AXIS", "I2_ROT", "I3_538X")):
            band_cycle += 1
            # Keep Band 1 primary (3 out of 4 cycles), interleave Band 2 (3.48..3.62) every 4th cycle!
            active_band = 2 if (band_cycle % 4 == 0) else 1
            seed_v = 75000 + band_cycle * 139 + rng.randint(1, 9999)
            n1, n2, n3 = generate_i_batch(
                core_539,
                core_538,
                seen_dom_hashes,
                seed=seed_v,
                band=active_band,
                n_i1=(180 if not queues["I1_CROSS_AXIS"] else 0),
                n_i2=(60 if not queues["I2_ROT"] else 0),
                n_i3=(60 if not queues["I3_538X"] else 0),
            )
            queues["I1_CROSS_AXIS"].extend(n1)
            queues["I2_ROT"].extend(n2)
            queues["I3_538X"].extend(n3)
            print(
                f"[FrontI-A][REFILL C{band_cycle} B{active_band}] I1={len(queues['I1_CROSS_AXIS'])} "
                f"I2={len(queues['I2_ROT'])} I3={len(queues['I3_538X'])}",
                flush=True,
            )

    def pop_t1() -> ICandidate | None:
        nonlocal t1_rr_idx
        ensure_queues()
        for _ in range(5):
            g = RR_311[t1_rr_idx % 5]
            t1_rr_idx += 1
            if queues[g]:
                return queues[g].pop(0)
        for g in ("I1_CROSS_AXIS", "I2_ROT", "I3_538X"):
            if queues[g]:
                return queues[g].pop(0)
        return None

    def pop_t2(max_take: int = 2) -> list[ICandidate]:
        nonlocal t2_rr_idx
        picked: list[ICandidate] = []
        for g in ("I1_CROSS_AXIS", "I2_ROT", "I3_538X"):
            surv_buckets[g].sort(key=lambda c: (c.band, c.avg_dom, -c.meta.get("n_4i", 0)))
        while len(picked) < max_take and any(surv_buckets.values()):
            found = False
            for _ in range(5):
                g = RR_311[t2_rr_idx % 5]
                t2_rr_idx += 1
                if surv_buckets[g]:
                    picked.append(surv_buckets[g].pop(0))
                    found = True
                    break
            if not found:
                break
        return picked

    last_refresh = time.monotonic()

    while not world_record_found():
        if time.monotonic() - last_refresh >= 40.0:
            refresh_live_4i()
            last_refresh = time.monotonic()

        # Optional G3 H1 Cleanup: STRICTLY 1 per >= 60 Tier-1 scans, max 30 min!
        if h1_queue and t1_since_h1 >= args.h1_interval_t1:
            t1_since_h1 = 0
            h1_job = h1_queue.pop(0)
            mix = "kc" if (len(h1_results) % 2 == 0) else "kcl"
            summary_state["h1_g3_remaining"] = [h["cid"] for h in h1_queue]
            hit = run_painless_job(
                cid=h1_job["cid"],
                wave_group=h1_job["wave_group"],
                wave="H1_G3_CLEANUP",
                band=1,
                dom_masks=h1_job["dom_masks"],
                dom_hash=h1_job["dom_hash"],
                avg_dom=h1_job["avg_dom"],
                parents=h1_job["parents"],
                meta_extra=h1_job["meta"],
                cpus=cpus,
                timeout_sec=args.h1_timeout,
                mix=mix,
                log_path=IA_H1_LOG,
                results_list=h1_results,
                summary_state=summary_state,
                stage_prefix="H1_G3",
            )
            summary_state["h1_g3_results"] = h1_results
            update_live(summary_state)
            if hit:
                return 0
            continue

        # --- Tier-1 Balanced 3:1:1 Sweep Burst (12x CaDiCaL/Kissat, 180s) ---
        summary_state["active_stage"] = f"IA_TIER1_12W_B{active_band}"
        summary_state["active_band"] = active_band
        summary_state["band_cycle"] = band_cycle
        update_live(summary_state)

        in_flight: dict[Any, ICandidate] = {}
        burst_done = 0
        trigger_t2 = False
        burst_cap = 30

        with ProcessPoolExecutor(max_workers=cpus) as pool:
            while len(in_flight) < cpus:
                cand = pop_t1()
                if cand is None:
                    break
                task_seq += 1
                solver = "cadical" if (task_seq % 2 == 1) else "kissat"
                fut = pool.submit(
                    _tier1_worker,
                    {
                        "cid": cand.cid,
                        "wave_group": cand.wave_group,
                        "wave": cand.wave,
                        "target_n": cand.target_n,
                        "dom_masks": cand.dom_masks,
                        "dom_hash": cand.dom_hash,
                        "avg_dom": cand.avg_dom,
                        "wildcards": cand.wildcards,
                        "parents": cand.parents,
                        "meta": cand.meta,
                        "solver": solver,
                        "timeout_sec": args.tier1_timeout,
                        "seed": 50000 + task_seq,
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
                        print(f"[FrontI-A][T1] ERROR {cand.cid}: {exc}", flush=True)
                        continue

                    col = res.pop("coloring", None)
                    res["band"] = cand.band
                    res["ts"] = time.time()
                    st_v = res["status"]

                    t1_counts["total"] += 1
                    t1_counts[st_v] = t1_counts.get(st_v, 0) + 1
                    gc = grp_counts[cand.wave_group]
                    gc["total"] += 1
                    gc[st_v] = gc.get(st_v, 0) + 1
                    avg_min, avg_max = min(avg_min, cand.avg_dom), max(avg_max, cand.avg_dom)
                    burst_done += 1
                    t1_since_h1 += 1

                    if st_v == "SAT" and col is not None:
                        rec = check_and_record_candidate(col, k=6, source=f"front_ia_t1_{cand.cid}", meta=res)
                        res["record"] = rec
                        append_log(IA_T1_LOG, res)
                        summary_state["active_stage"] = "RECORD_FOUND"
                        summary_state["t1_counts"] = t1_counts
                        update_live(summary_state)
                        print(f"[FrontI-A][T1] !!! DOUBLE-VERIFIED WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)
                        return 0

                    append_log(IA_T1_LOG, res)
                    recent_t1.append(
                        {
                            "cid": cand.cid,
                            "grp": cand.wave_group,
                            "wave": cand.wave,
                            "band": cand.band,
                            "avg_dom": cand.avg_dom,
                            "vars": res["num_vars"],
                            "cls": res["num_clauses"],
                            "solver": res["solver"],
                            "status": st_v,
                            "wall_sec": res["wall_sec"],
                        }
                    )
                    recent_t1 = recent_t1[-25:]

                    if st_v == "TIMEOUT" and cand.dom_hash not in t2_done_hashes:
                        surv_buckets[cand.wave_group].append(cand)
                        print(
                            f"[FrontI-A][SURV {cand.wave_group} B{cand.band}] {cand.cid} avg={cand.avg_dom} "
                            f"axes={cand.meta.get('axes', cand.meta.get('M', '?'))} {res['num_vars']}v {res['solver']} survived {res['wall_sec']}s!",
                            flush=True,
                        )
                    elif t1_counts["total"] % 6 == 0 or res["wall_sec"] >= 30.0:
                        print(
                            f"[FrontI-A][T1 #{t1_counts['total']} {cand.wave_group}] {cand.cid} "
                            f"avg={cand.avg_dom} {res['solver']} -> {st_v} ({res['wall_sec']}s)",
                            flush=True,
                        )

                    if time.monotonic() - last_refresh >= 40.0:
                        refresh_live_4i()
                        last_refresh = time.monotonic()

                    tot_survs = sum(len(surv_buckets[g]) for g in ("I1_CROSS_AXIS", "I2_ROT", "I3_538X"))
                    if (burst_done >= 15 and tot_survs >= 2) or burst_done >= burst_cap:
                        trigger_t2 = True

                    summary_state.update(
                        {
                            "live_ingested_4i_basins": live_ingested_4i,
                            "queues_remaining": {g: len(queues[g]) for g in ("I1_CROSS_AXIS", "I2_ROT", "I3_538X")},
                            "t1_counts": t1_counts,
                            "grp_counts": grp_counts,
                            "avg_dom_range": [round(avg_min, 4), round(avg_max, 4)],
                            "survivors_by_group": {g: len(surv_buckets[g]) for g in ("I1_CROSS_AXIS", "I2_ROT", "I3_538X")},
                            "recent_t1": recent_t1[-12:],
                        }
                    )
                    update_live(summary_state)

                    if not trigger_t2 and not world_record_found():
                        nxt = pop_t1()
                        if nxt is not None:
                            task_seq += 1
                            solver = "cadical" if (task_seq % 2 == 1) else "kissat"
                            nfut = pool.submit(
                                _tier1_worker,
                                {
                                    "cid": nxt.cid,
                                    "wave_group": nxt.wave_group,
                                    "wave": nxt.wave,
                                    "target_n": nxt.target_n,
                                    "dom_masks": nxt.dom_masks,
                                    "dom_hash": nxt.dom_hash,
                                    "avg_dom": nxt.avg_dom,
                                    "wildcards": nxt.wildcards,
                                    "parents": nxt.parents,
                                    "meta": nxt.meta,
                                    "solver": solver,
                                    "timeout_sec": args.tier1_timeout,
                                    "seed": 50000 + task_seq,
                                },
                            )
                            in_flight[nfut] = nxt

        # --- Tier-2 Balanced 3:1:1 PaInleSS on Top 2 Survivors (Smallest avg_dom First!) ---
        if not world_record_found():
            batch_survs = pop_t2(max_take=2)
            for idx, s in enumerate(batch_survs):
                t2_done_hashes.add(s.dom_hash)
                summary_state["survivors_by_group"] = {g: len(surv_buckets[g]) for g in ("I1_CROSS_AXIS", "I2_ROT", "I3_538X")}
                mix = "kc" if ((len(t2_results) + idx) % 2 == 0) else "kcl"
                hit = run_painless_job(
                    cid=s.cid,
                    wave_group=s.wave_group,
                    wave=s.wave,
                    band=s.band,
                    dom_masks=s.dom_masks,
                    dom_hash=s.dom_hash,
                    avg_dom=s.avg_dom,
                    parents=s.parents,
                    meta_extra=s.meta,
                    cpus=cpus,
                    timeout_sec=tier2_budget_sec(s.avg_dom, s.band),
                    mix=mix,
                    log_path=IA_T2_LOG,
                    results_list=t2_results,
                    summary_state=summary_state,
                    stage_prefix="I_T2",
                )
                summary_state["t2_done"] = len(t2_results)
                summary_state["t2_unsat"] = sum(1 for r in t2_results if r["status"] == "UNSAT")
                summary_state["t2_timeout"] = sum(1 for r in t2_results if r["status"] == "TIMEOUT")
                summary_state["t2_results"] = t2_results[-15:]
                update_live(summary_state)
                if hit:
                    return 0

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
