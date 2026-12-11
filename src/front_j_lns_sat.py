#!/usr/bin/env python3
"""Front J-A (12 Cores, Phase 4J): Fixed-Pair Propagation-Calibrated Surgical LNS SAT + Dual-Axis Hybrid + Ultra-Wide Cross.

Architecture (2 : 2 : 1 Weighted Round-Robin in BOTH Tier 1 & Tier 2, NO 426v rollover!):
  - Mandatory Pre-Propagation Gate (`propagate_fixed_domains`, < 1 ms):
      * Fixed-point unit/pair propagation over all fixed (len==1) nodes:
          - Binary double rules: x fixed to c => forbid c on 2x and x/2 (if x even)
          - Pair sum/diff rules: x, y fixed to c => forbid c on x+y and |x-y|
      * Immediately rejects any trivial_unsat (len==0) in < 1 ms (ZERO wasted SAT calls!).
      * Measures TRUE post-propagation complexity:
          eff_branch_vars = sum(len(dom[x]) for x in 1..N if len(dom[x]) >= 2)
          eff_free_nodes  = count(len(dom[x]) >= 2)
  - Per-Wave Auto-Tuner (tracked separately for J1_LNS_PURE and J2_LNS_HYBRID every 20 Tier-1 runs):
      * >= 85% fast UNSAT (<30s) -> shift [lo, hi] by +120 (max [1550..2050])
      * >= 75% 180s TIMEOUT      -> shift [lo, hi] by -100 (min [850..1350])
  - 3 Waves (J1 : J2 : J3 = 2 : 2 : 1):
      * J1_LNS_PURE (40%): Single top c=1 basin (4j anti-twin/ultra-wide first!). Conflict triple + 1-hop Schur
        neighbors + [1..32] + center-twin band [best_M//2 - 18 .. +18] NEVER fixed (always 6 colors).
        Binary-search N_fix on safe outer nodes (70% non-conflict high-sym + 30% random) to hit live J1 target
        eff_branch_vars (initial [1150..1650], eff_free_nodes >= 280)!
      * J2_LNS_HYBRID (40%): 2 distinct-axis, disjoint-conflict c=1 basins (Hungarian aligned). Both conflict
        neighborhoods + [1..28] + both center-twin bands 6-color; disagree nodes split 2-color/6-color; binary-search
        pinned agreeing outer nodes to hit live J2 target eff_branch_vars (initial [1200..1700], eff_free_nodes >= 280)!
      * J3_CROSS_WIDE (20%): >= 3 distinct axes (>= 1 from 4j anti-twin or M >= 581), disjoint conflicts,
        avg_dom in [3.25..3.58], propagation-verified!
  - 2-Tier Solver + Infinite Live 4j Refresh:
      * Tier 1: 12x CaDiCaL/Kissat (180s) -> saves all 180s survivors
      * Tier 2: 12c PaInleSS (kc/kcl, 2:2:1 RR, lowest eff_branch_vars first, 18m/24m budget).
"""
from __future__ import annotations

import argparse
import json
import random
import sys
import tempfile
import time
from collections import deque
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
    zm_orbit_signature,
)
from front_h_shifted_sat import INTERIOR_STARS, _tier1_worker, build_bounds_safe_domains
from front_i_cross_axis_sat import best_mirror_axis_wide
from record_guard import check_and_record_candidate, world_record_found
from sat_common import (
    CHECKPOINTS_DIR,
    PROJECT_ROOT,
    double_verify,
    find_schur_conflicts,
    load_coloring,
    write_dimacs,
)

LOG_DIR = PROJECT_ROOT / "logs" / "phase4j"
JA_T1_LOG = LOG_DIR / "front_j_a_t1.jsonl"
JA_T2_LOG = LOG_DIR / "front_j_a_t2.jsonl"
JA_TUNER_LOG = LOG_DIR / "auto_tuner.jsonl"
JA_LIVE = LOG_DIR / "front_j_a_live.json"
EVENTS_4J = LOG_DIR / "c1_4j_events.jsonl"

RR_221 = ("J1_LNS_PURE", "J2_LNS_HYBRID", "J1_LNS_PURE", "J2_LNS_HYBRID", "J3_CROSS_WIDE")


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
    _atomic_write_json(JA_LIVE, state)


# =============================================================================
# 1. Mandatory Fixed-Pair Propagation Gate (< 1 ms)
# =============================================================================

def propagate_fixed_domains(dom_masks: list[int], target_n: int = 539) -> dict[str, Any]:
    """Fixed-point unit + fixed-pair Schur propagation over 1-indexed dom_masks[1..target_n] (< 1 ms!).

    dom_masks MUST be 1-indexed of length >= target_n + 1 (dom_masks[0] == 0, dom_masks[x] for x in 1..target_n).
    For every fixed node x (dom[x] == {c}):
      - Binary double clauses: forbid c on 2x (if <=N) and x//2 (if x even).
      - Fixed-pair clauses: for every already-fixed y of same color c, forbid c on x+y (if <=N) and |x-y| (if >=1).
    Any newly forced singleton (popcount==1) is enqueued until fixed point or empty domain (trivial_unsat).
    """
    assert len(dom_masks) >= target_n + 1, f"Expected 1-indexed dom_masks len>={target_n+1}, got {len(dom_masks)}"
    d = [0] + [int(dom_masks[x]) & FULL_MASK for x in range(1, target_n + 1)]
    q: deque[tuple[int, int]] = deque()
    for x in range(1, target_n + 1):
        m = d[x]
        if m == 0:
            return {"dom": d, "trivial_unsat": True, "eff_branch_vars": 0, "eff_free_nodes": 0, "eff_fixed_nodes": target_n, "avg_dom": 0.0}
        if (m & (m - 1)) == 0:
            q.append((x, m.bit_length() - 1))

    fixed_by_c: list[list[int]] = [[] for _ in range(6)]
    in_fixed = [False] * (target_n + 1)

    while q:
        x, c = q.popleft()
        bit = 1 << c
        if (d[x] & bit) == 0:
            return {"dom": d, "trivial_unsat": True, "eff_branch_vars": 0, "eff_free_nodes": 0, "eff_fixed_nodes": target_n, "avg_dom": 0.0}
        if in_fixed[x]:
            continue

        # 1. Binary double rules: x + x = 2x and (x/2) + (x/2) = x
        u2 = x + x
        if u2 <= target_n and (d[u2] & bit):
            d[u2] &= ~bit
            m2 = d[u2]
            if m2 == 0:
                return {"dom": d, "trivial_unsat": True, "eff_branch_vars": 0, "eff_free_nodes": 0, "eff_fixed_nodes": target_n, "avg_dom": 0.0}
            if (m2 & (m2 - 1)) == 0 and not in_fixed[u2]:
                q.append((u2, m2.bit_length() - 1))

        if (x & 1) == 0:
            uh = x >> 1
            if d[uh] & bit:
                d[uh] &= ~bit
                mh = d[uh]
                if mh == 0:
                    return {"dom": d, "trivial_unsat": True, "eff_branch_vars": 0, "eff_free_nodes": 0, "eff_fixed_nodes": target_n, "avg_dom": 0.0}
                if (mh & (mh - 1)) == 0 and not in_fixed[uh]:
                    q.append((uh, mh.bit_length() - 1))

        # 2. Fixed-pair sum & difference rules with all previously fixed nodes of color c
        for y in fixed_by_c[c]:
            s = x + y
            if s <= target_n and (d[s] & bit):
                d[s] &= ~bit
                ms = d[s]
                if ms == 0:
                    return {"dom": d, "trivial_unsat": True, "eff_branch_vars": 0, "eff_free_nodes": 0, "eff_fixed_nodes": target_n, "avg_dom": 0.0}
                if (ms & (ms - 1)) == 0 and not in_fixed[s]:
                    q.append((s, ms.bit_length() - 1))
            diff = x - y if x > y else y - x
            if diff >= 1 and (d[diff] & bit):
                d[diff] &= ~bit
                md = d[diff]
                if md == 0:
                    return {"dom": d, "trivial_unsat": True, "eff_branch_vars": 0, "eff_free_nodes": 0, "eff_fixed_nodes": target_n, "avg_dom": 0.0}
                if (md & (md - 1)) == 0 and not in_fixed[diff]:
                    q.append((diff, md.bit_length() - 1))

        in_fixed[x] = True
        fixed_by_c[c].append(x)

    ebv = 0
    free_n = 0
    tot_bits = 0
    for x in range(1, target_n + 1):
        bc = d[x].bit_count()
        tot_bits += bc
        if bc >= 2:
            ebv += bc
            free_n += 1
    return {
        "dom": d,
        "trivial_unsat": False,
        "eff_branch_vars": ebv,
        "eff_free_nodes": free_n,
        "eff_fixed_nodes": target_n - free_n,
        "avg_dom": round(tot_bits / target_n, 4),
    }


# =============================================================================
# 2. Multi-Axis Basin Pool (Scanning M in 528..625, Prioritizing 4j Anti-Twin & Ultra-Wide!)
# =============================================================================

@dataclass
class LnsBasin:
    uid: str
    source: str
    n: int
    arr0: np.ndarray
    conflicts: list[tuple[int, int, int, int]]
    conf_nodes: set[int]
    best_m: int
    best_pal: float
    is_non2x: bool
    is_4j: bool
    is_antitwin_or_wide: bool
    priority: int  # 0 = 4j anti-twin/ultra-wide, 1 = other 4j, 2 = 4i/4h/stars, 3 = other non2x, 4 = legacy


@dataclass
class JCandidate:
    cid: str
    wave_group: str  # "J1_LNS_PURE" | "J2_LNS_HYBRID" | "J3_CROSS_WIDE"
    wave: str
    target_n: int
    dom_masks: list[int]  # ALREADY propagated via propagate_fixed_domains!
    dom_hash: str
    avg_dom: float
    eff_branch_vars: int
    eff_free_nodes: int
    n_fix: int
    parents: list[str]
    meta: dict[str, Any] = field(default_factory=dict)


def _load_4j_meta_map() -> dict[str, dict[str, Any]]:
    mp: dict[str, dict[str, Any]] = {}
    for ev in read_jsonl(EVENTS_4J):
        f = ev.get("file", "")
        if f:
            mp[Path(f).name] = ev
    return mp


def load_lns_pool(
    seen_paths: set[str],
    orbits_seen: set[str],
    live_mode: bool = False,
) -> tuple[list[LnsBasin], dict[str, int]]:
    stats = {"scanned": 0, "valid_c1": 0, "zm_dedup_dropped": 0, "new_basins": 0, "skipped_race": 0}
    out: list[LnsBasin] = []
    meta_4j = _load_4j_meta_map()

    if live_mode:
        paths = sorted(CHECKPOINTS_DIR.glob("c1_n539_4j_*.txt"), key=lambda p: p.stat().st_mtime, reverse=True)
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

        best_m, best_pal = best_mirror_axis_wide(arr0, 528, 625)
        is_n2 = confs[0][0] != confs[0][1]
        is_4j = "_4j_" in p.name
        ev4j = meta_4j.get(p.name, {})
        is_at_or_wide = bool(
            (is_4j and (float(ev4j.get("antiMult", 0.0)) > 0.0 or int(ev4j.get("M", 0)) >= 581 or not ev4j.get("center_twin_best", True)))
            or best_m >= 581
        )
        is_4ih = ("_4i_" in p.name) or ("_4h_" in p.name)
        is_star = p.stem in INTERIOR_STARS
        if is_4j and is_at_or_wide:
            prio = 0
        elif is_4j:
            prio = 1
        elif is_4ih or is_star or best_m >= 581:
            prio = 2
        elif is_n2:
            prio = 3
        else:
            prio = 4

        out.append(
            LnsBasin(
                uid=p.stem,
                source=p.name,
                n=539,
                arr0=arr0,
                conflicts=confs,
                conf_nodes={confs[0][0], confs[0][1], confs[0][2]},
                best_m=best_m,
                best_pal=best_pal,
                is_non2x=is_n2,
                is_4j=is_4j,
                is_antitwin_or_wide=is_at_or_wide,
                priority=prio,
            )
        )
        stats["new_basins"] += 1

    out.sort(key=lambda b: (b.priority, -int(b.is_non2x), -b.best_pal))
    return out, stats


def select_core_lns(basins: list[LnsBasin], max_core: int = 220) -> list[LnsBasin]:
    chosen: list[LnsBasin] = []
    used: set[str] = set()
    for b in basins:
        if b.priority <= 2 and b.uid not in used and len(chosen) < max_core - 30:
            chosen.append(b)
            used.add(b.uid)
    by_m: dict[int, list[LnsBasin]] = {}
    for b in basins:
        if b.uid not in used:
            by_m.setdefault(b.best_m, []).append(b)
    for m in sorted(by_m.keys(), reverse=True):
        for b in by_m[m][:5]:
            if len(chosen) >= max_core:
                break
            if b.uid not in used:
                chosen.append(b)
                used.add(b.uid)
    for b in basins:
        if len(chosen) >= max_core:
            break
        if b.uid not in used:
            chosen.append(b)
            used.add(b.uid)
    return chosen


# =============================================================================
# 3. Wave Generators: J1_LNS_PURE, J2_LNS_HYBRID, J3_CROSS_WIDE
# =============================================================================

def _conflict_1hop_nodes(conf: tuple[int, int, int, int], best_m: int, target_n: int) -> set[int]:
    a, b, z, _ = conf
    raw = {
        a, b, z,
        b - a, z - a, z - b,
        2 * a, 2 * b, a + z, b + z,
        best_m - a, best_m - b, best_m - z,
    }
    return {x for x in raw if 1 <= x <= target_n}


def make_j1_lns_pure_candidate(
    arr0: np.ndarray,
    uid: str,
    conf: tuple[int, int, int, int],
    best_m: int,
    seen_hashes: set[str],
    rng: random.Random,
    ebv_lo: int = 1150,
    ebv_hi: int = 1650,
    min_free_nodes: int = 280,
    target_n: int = 539,
    wave_label: str = "J1_LNS_PURE",
) -> JCandidate | None:
    """Surgical LNS: pin N_fix safe outer nodes (binary-searched via propagate_fixed_domains to hit [ebv_lo..ebv_hi]!)."""
    conf_col = int(arr0[conf[0] - 1])
    protected = _conflict_1hop_nodes(conf, best_m, target_n)
    protected.update(range(1, min(33, target_n + 1)))  # [1..32] small high-degree backbone NEVER fixed!
    mid = best_m // 2
    protected.update(range(max(1, mid - 18), min(target_n, mid + 18) + 1))  # center-twin magnet band NEVER fixed!

    # 2-Color-Block Surgical LNS (avoids 6-way percolation avalanche at N_fix=98!):
    # Anchor ONLY 2 non-conflict color classes outside protected cavity so 4 FULL color classes
    # (including the conflict color!) remain 100% free to reorganize globally!
    other_cols = sorted(
        [c for c in range(6) if c != conf_col],
        key=lambda c: -int(np.sum(arr0[:target_n] == c)),
    )
    r_pick = rng.random()
    if r_pick < 0.45:
        keep2 = {other_cols[0], other_cols[1]}
    elif r_pick < 0.80:
        keep2 = set(rng.choice([(other_cols[0], other_cols[2]), (other_cols[1], other_cols[2]), (other_cols[0], other_cols[3])]))
    else:
        keep2 = set(rng.sample(other_cols, 2))
    extra_col = next(c for c in other_cols if c not in keep2)

    safe_sym_k2: list[int] = []
    safe_oth_k2: list[int] = []
    safe_c3: list[int] = []
    for x in range(1, target_n + 1):
        if x in protected:
            continue
        cx = int(arr0[x - 1])
        mx = best_m - x
        is_sym = (1 <= mx <= target_n and int(arr0[mx - 1]) == cx)
        if cx in keep2:
            if is_sym:
                safe_sym_k2.append(x)
            else:
                safe_oth_k2.append(x)
        elif cx == extra_col:
            safe_c3.append(x)

    rng.shuffle(safe_sym_k2)
    rng.shuffle(safe_oth_k2)
    rng.shuffle(safe_c3)

    # Interleave 70% high-sym + 30% random within the 2 non-conflict classes, then optional 3rd non-conflict class only if needed!
    ordered_pool: list[int] = []
    i_s = i_o = 0
    while i_s < len(safe_sym_k2) or i_o < len(safe_oth_k2):
        if i_s < len(safe_sym_k2) and (i_o >= len(safe_oth_k2) or rng.random() < 0.70):
            ordered_pool.append(safe_sym_k2[i_s])
            i_s += 1
        else:
            ordered_pool.append(safe_oth_k2[i_o])
            i_o += 1
    ordered_pool.extend(safe_c3[:40])

    if len(ordered_pool) < 60:
        return None

    def eval_nfix(nf: int) -> dict[str, Any]:
        dom = [0] + [FULL_MASK] * target_n
        for x in ordered_pool[:nf]:
            dom[x] = 1 << int(arr0[x - 1])
        return propagate_fixed_domains(dom, target_n=target_n)

    goal_ebv = rng.randint(ebv_lo + 25, max(ebv_lo + 25, ebv_hi - 25))
    lo, hi = 60, min(len(ordered_pool), 255)
    best_hit: tuple[int, dict[str, Any], int] | None = None  # (abs_err, prop_res, nf)

    # Monotonic binary search on N_fix (~9 evals = < 3 ms!)
    for _ in range(10):
        if lo > hi:
            break
        mid_nf = (lo + hi) // 2
        pr = eval_nfix(mid_nf)
        if pr["trivial_unsat"]:
            hi = mid_nf - 1
            continue
        ebv = pr["eff_branch_vars"]
        fn = pr["eff_free_nodes"]
        if ebv_lo <= ebv <= ebv_hi and fn >= min_free_nodes:
            err = abs(ebv - goal_ebv)
            if best_hit is None or err < best_hit[0]:
                best_hit = (err, pr, mid_nf)
        if ebv > goal_ebv and fn >= min_free_nodes:
            lo = mid_nf + 1
        else:
            hi = mid_nf - 1

    # Local fine scan around best/lo if binary search stepped slightly past band
    if best_hit is None:
        for delta in (-16, -12, -8, -4, 0, 4, 8, 12, 16):
            nf = max(25, min(len(ordered_pool), lo + delta))
            pr = eval_nfix(nf)
            if not pr["trivial_unsat"] and ebv_lo <= pr["eff_branch_vars"] <= ebv_hi and pr["eff_free_nodes"] >= min_free_nodes:
                err = abs(pr["eff_branch_vars"] - goal_ebv)
                if best_hit is None or err < best_hit[0]:
                    best_hit = (err, pr, nf)

    if best_hit is None:
        return None

    _, pr, nf = best_hit
    dom_prop = pr["dom"]
    dh = domain_hash(dom_prop, target_n)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return JCandidate(
        cid=f"{wave_label}_{dh[:10]}",
        wave_group="J1_LNS_PURE",
        wave=wave_label,
        target_n=target_n,
        dom_masks=dom_prop,
        dom_hash=dh,
        avg_dom=pr["avg_dom"],
        eff_branch_vars=pr["eff_branch_vars"],
        eff_free_nodes=pr["eff_free_nodes"],
        n_fix=nf,
        parents=[uid],
        meta={
            "M": best_m,
            "conf": list(conf[:3]),
            "protected_nodes": len(protected),
            "n_fix_init": nf,
            "eff_fixed_nodes": pr["eff_fixed_nodes"],
        },
    )


def make_j2_lns_hybrid_candidate(
    b1: LnsBasin,
    b2: LnsBasin,
    seen_hashes: set[str],
    rng: random.Random,
    ebv_lo: int = 1200,
    ebv_hi: int = 1700,
    min_free_nodes: int = 280,
    target_n: int = 539,
    wave_label: str = "J2_LNS_HYBRID",
) -> JCandidate | None:
    """Dual-axis hybrid LNS bridge: 2 distinct-axis, disjoint-conflict basins calibrated via propagate_fixed_domains!"""
    if b1.best_m == b2.best_m or (b1.conf_nodes & b2.conf_nodes):
        return None
    al2, ov = align_colors_exact(b1.arr0, b2.arr0)

    protected = _conflict_1hop_nodes(b1.conflicts[0], b1.best_m, target_n) | _conflict_1hop_nodes(b2.conflicts[0], b2.best_m, target_n)
    protected.update(range(1, min(29, target_n + 1)))  # [1..28] ALWAYS 6 colors!
    for ax in (b1.best_m, b2.best_m):
        mid = ax // 2
        protected.update(range(max(1, mid - 14), min(target_n, mid + 14) + 1))

    # Build base template:
    #  - protected -> 6 colors
    #  - disagreeing outer nodes -> 55% 2-color union {c1,c2}, 45% full 6-color!
    #  - agreeing outer nodes -> initially 6 colors (or 2 colors), then binary-search pinning N_fix of them to 1 color!
    base_dom = [0] + [FULL_MASK] * target_n
    agree_outer: list[int] = []
    disagree_2col = 0
    for x in range(1, target_n + 1):
        if x in protected:
            base_dom[x] = FULL_MASK
            continue
        c1, c2 = int(b1.arr0[x - 1]), int(al2[x - 1])
        if c1 == c2:
            agree_outer.append(x)
            base_dom[x] = FULL_MASK
        else:
            if rng.random() < 0.55:
                base_dom[x] = (1 << c1) | (1 << c2)
                disagree_2col += 1
            else:
                base_dom[x] = FULL_MASK

    rng.shuffle(agree_outer)
    extra_outer = [
        x for x in range(1, target_n + 1)
        if x not in protected and x not in set(agree_outer) and base_dom[x] == FULL_MASK
    ]
    rng.shuffle(extra_outer)
    pin_pool = agree_outer + extra_outer
    if len(pin_pool) < 40:
        return None

    def eval_nfix(nf: int) -> dict[str, Any]:
        dom = list(base_dom)
        for x in pin_pool[:nf]:
            dom[x] = 1 << int(b1.arr0[x - 1])
        return propagate_fixed_domains(dom, target_n=target_n)

    goal_ebv = rng.randint(ebv_lo + 25, max(ebv_lo + 25, ebv_hi - 25))
    lo, hi = 20, min(len(pin_pool), 220)
    best_hit: tuple[int, dict[str, Any], int] | None = None

    for _ in range(10):
        if lo > hi:
            break
        mid_nf = (lo + hi) // 2
        pr = eval_nfix(mid_nf)
        if pr["trivial_unsat"]:
            hi = mid_nf - 1
            continue
        ebv = pr["eff_branch_vars"]
        fn = pr["eff_free_nodes"]
        if ebv_lo <= ebv <= ebv_hi and fn >= min_free_nodes:
            err = abs(ebv - goal_ebv)
            if best_hit is None or err < best_hit[0]:
                best_hit = (err, pr, mid_nf)
        if ebv > goal_ebv and fn >= min_free_nodes:
            lo = mid_nf + 1
        else:
            hi = mid_nf - 1

    if best_hit is None:
        for delta in (-14, -8, -4, 0, 4, 8, 14):
            nf = max(15, min(len(pin_pool), lo + delta))
            pr = eval_nfix(nf)
            if not pr["trivial_unsat"] and ebv_lo <= pr["eff_branch_vars"] <= ebv_hi and pr["eff_free_nodes"] >= min_free_nodes:
                err = abs(pr["eff_branch_vars"] - goal_ebv)
                if best_hit is None or err < best_hit[0]:
                    best_hit = (err, pr, nf)

    if best_hit is None:
        return None

    _, pr, nf = best_hit
    dom_prop = pr["dom"]
    dh = domain_hash(dom_prop, target_n)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return JCandidate(
        cid=f"{wave_label}_{dh[:10]}",
        wave_group="J2_LNS_HYBRID",
        wave=wave_label,
        target_n=target_n,
        dom_masks=dom_prop,
        dom_hash=dh,
        avg_dom=pr["avg_dom"],
        eff_branch_vars=pr["eff_branch_vars"],
        eff_free_nodes=pr["eff_free_nodes"],
        n_fix=nf,
        parents=[b1.uid, b2.uid],
        meta={
            "axes": [b1.best_m, b2.best_m],
            "overlap": round(ov, 4),
            "agree_outer": len(agree_outer),
            "disagree_2col": disagree_2col,
            "n_fix_init": nf,
            "eff_fixed_nodes": pr["eff_fixed_nodes"],
        },
    )


def make_j3_cross_wide_candidate(
    basins: list[LnsBasin],
    seen_hashes: set[str],
    rng: random.Random,
    wave_label: str = "J3_CROSS_WIDE",
) -> JCandidate | None:
    """Ultra-wide multi-axis (>=3 distinct axes, >=1 4j/M>=581) Family F5 union (avg_dom in [3.25..3.58]), prop-verified!"""
    if len(basins) < 3:
        return None
    axes = [b.best_m for b in basins]
    if len(set(axes)) < 3:
        return None
    if not any(b.is_4j or b.best_m >= 581 for b in basins):
        return None
    cnodes: set[int] = set()
    for b in basins:
        if cnodes & b.conf_nodes:
            return None
        cnodes |= b.conf_nodes

    ref = basins[0].arr0
    aligned = [ref]
    for b in basins[1:]:
        al, _ = align_colors_exact(ref, b.arr0)
        aligned.append(al)

    hint = rng.uniform(3.28, 3.55)
    dom, avg, wc = build_bounds_safe_domains(
        aligned, target_n=539, conflict_nodes=cnodes,
        min_avg_dom=3.25, max_avg_dom=3.58, max_extra_wc=72,
        always_open_conflicts=True, target_avg_hint=hint,
    )
    if dom is None or not (3.25 <= avg <= 3.58):
        return None
    pr = propagate_fixed_domains(dom, target_n=539)
    if pr["trivial_unsat"]:
        return None
    dom_prop = pr["dom"]
    dh = domain_hash(dom_prop, 539)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return JCandidate(
        cid=f"{wave_label}_{dh[:10]}",
        wave_group="J3_CROSS_WIDE",
        wave=wave_label,
        target_n=539,
        dom_masks=dom_prop,
        dom_hash=dh,
        avg_dom=pr["avg_dom"],
        eff_branch_vars=pr["eff_branch_vars"],
        eff_free_nodes=pr["eff_free_nodes"],
        n_fix=pr["eff_fixed_nodes"],
        parents=[b.uid for b in basins],
        meta={
            "axes": axes,
            "n_distinct_axes": len(set(axes)),
            "pre_avg_dom": round(avg, 4),
            "n_4j": sum(1 for b in basins if b.is_4j),
        },
    )


def generate_j_batch(
    core: list[LnsBasin],
    seen_hashes: set[str],
    seed: int,
    j1_band: tuple[int, int] = (1150, 1650),
    j2_band: tuple[int, int] = (1200, 1700),
    n_j1: int = 120,
    n_j2: int = 120,
    n_j3: int = 60,
) -> tuple[list[JCandidate], list[JCandidate], list[JCandidate]]:
    rng = random.Random(seed)
    fresh = [b for b in core if b.priority <= 2] or core
    wide_or_4j = [b for b in core if b.is_4j or b.best_m >= 581] or fresh
    mid_stars = [b for b in core if b.best_m <= 561] or core

    # 1. J1_LNS_PURE (40%)
    q1: list[JCandidate] = []
    tries = 0
    while len(q1) < n_j1 and tries < n_j1 * 8:
        tries += 1
        b = rng.choice(fresh if rng.random() < 0.80 else core)
        c = make_j1_lns_pure_candidate(
            b.arr0, b.uid, b.conflicts[0], b.best_m, seen_hashes, rng,
            ebv_lo=j1_band[0], ebv_hi=j1_band[1], min_free_nodes=280, target_n=539, wave_label="J1_LNS_PURE",
        )
        if c is not None:
            q1.append(c)
    q1.sort(key=lambda c: c.eff_branch_vars)

    # 2. J2_LNS_HYBRID (40%)
    q2: list[JCandidate] = []
    tries = 0
    while len(q2) < n_j2 and tries < n_j2 * 10:
        tries += 1
        b1 = rng.choice(wide_or_4j if rng.random() < 0.70 else fresh)
        b2 = rng.choice(mid_stars if rng.random() < 0.65 else core)
        c = make_j2_lns_hybrid_candidate(
            b1, b2, seen_hashes, rng,
            ebv_lo=j2_band[0], ebv_hi=j2_band[1], min_free_nodes=280, target_n=539, wave_label="J2_LNS_HYBRID",
        )
        if c is not None:
            q2.append(c)
    q2.sort(key=lambda c: c.eff_branch_vars)

    # 3. J3_CROSS_WIDE (20%)
    q3: list[JCandidate] = []
    by_ax: dict[int, list[LnsBasin]] = {}
    for b in core:
        by_ax.setdefault(b.best_m, []).append(b)
    all_axes = sorted(by_ax.keys())
    tries = 0
    while len(q3) < n_j3 and tries < n_j3 * 25 and len(all_axes) >= 3:
        tries += 1
        anc = rng.choice(wide_or_4j)
        k = rng.choice((4, 4, 5))
        chosen = [anc]
        used_ax = {anc.best_m}
        used_cn = set(anc.conf_nodes)
        used_id = {anc.uid}
        other_ax = [m for m in all_axes if m != anc.best_m]
        rng.shuffle(other_ax)
        for m in other_ax:
            if len(chosen) >= k:
                break
            for cb in by_ax[m][:6]:
                if cb.uid not in used_id and not (cb.conf_nodes & used_cn):
                    chosen.append(cb)
                    used_ax.add(cb.best_m)
                    used_cn |= cb.conf_nodes
                    used_id.add(cb.uid)
                    break
        if len(chosen) == k and len(used_ax) >= 3:
            c = make_j3_cross_wide_candidate(chosen, seen_hashes, rng, wave_label="J3_CROSS_WIDE")
            if c is not None:
                q3.append(c)
    q3.sort(key=lambda c: c.eff_branch_vars)

    return q1, q2, q3


# =============================================================================
# 4. PaInleSS 12c Tier-2 Runner
# =============================================================================

def run_painless_t2(
    cand: JCandidate,
    cpus: int,
    mix: str,
    results_list: list[dict[str, Any]],
    summary_state: dict[str, Any],
) -> bool:
    if world_record_found():
        return True
    meta = build_f5_domain_cnf(cand.dom_masks, 539)
    if meta.get("trivial_unsat"):
        return False
    n_vars = int(meta["num_vars"])
    n_clauses = int(meta["num_clauses"])
    timeout_sec = 1080.0 if cand.eff_branch_vars <= 1450 else 1440.0  # 18m / 24m

    summary_state["active_stage"] = f"J_T2_{cand.cid}"
    summary_state["active_painless"] = {
        "cid": cand.cid,
        "wave_group": cand.wave_group,
        "wave": cand.wave,
        "eff_branch_vars": cand.eff_branch_vars,
        "eff_free_nodes": cand.eff_free_nodes,
        "n_fix": cand.n_fix,
        "avg_dom": cand.avg_dom,
        "num_vars": n_vars,
        "num_clauses": n_clauses,
        "cpus": cpus,
        "mix": mix,
        "timeout_sec": round(timeout_sec, 1),
        "started_utc": _now_iso(),
    }
    update_live(summary_state)
    print(
        f"[FrontJ-A][T2] START {cpus}c PaInleSS {cand.cid} grp={cand.wave_group} ebv={cand.eff_branch_vars} "
        f"free={cand.eff_free_nodes} n_fix={cand.n_fix} vars={n_vars} cls={n_clauses} mix={mix} t={timeout_sec/60:.0f}m",
        flush=True,
    )
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="f4j_pl_") as td:
        cnf_path = Path(td) / f"{cand.cid}.cnf"
        write_dimacs(cnf_path, n_vars, meta["clauses"])
        p_res = solve_cnf_painless(cnf_path, cpus=cpus, timeout_sec=timeout_sec, solver_mix=mix)
    wall = round(time.monotonic() - t0, 3)
    st = p_res["status"]

    rec_row: dict[str, Any] = {
        "cid": cand.cid,
        "wave_group": cand.wave_group,
        "wave": cand.wave,
        "dom_hash": cand.dom_hash,
        "avg_dom": cand.avg_dom,
        "eff_branch_vars": cand.eff_branch_vars,
        "eff_free_nodes": cand.eff_free_nodes,
        "n_fix": cand.n_fix,
        "parents": cand.parents,
        "meta": cand.meta,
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
        rec = check_and_record_candidate(col, k=6, source=f"front_ja_t2_{cand.cid}", meta=rec_row)
        rec_row["record"] = rec
        if rec.get("record_found"):
            hit = True
            summary_state["active_stage"] = "RECORD_FOUND"
            print(f"[FrontJ-A][T2] !!! DOUBLE-VERIFIED WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)

    append_log(JA_T2_LOG, rec_row)
    results_list.append(rec_row)
    summary_state["active_painless"] = None
    print(f"[FrontJ-A][T2] DONE {cand.cid}: {st} wall={wall}s", flush=True)
    return hit


# =============================================================================
# 5. Selftest: REAL c=1 -> c=0 LNS Repair on N=538 (PASS_4J_LNS_REPAIR_538_C0)
# =============================================================================

def run_selftest() -> int:
    t0 = time.monotonic()
    rng = random.Random(4102026)

    print("[4J-SELFTEST] 1. Unit-testing propagate_fixed_domains (<1ms fixed-pair propagation)...", flush=True)
    # (a) 1+1=2 immediate contradiction (1-indexed dom[1..539])
    d_bad = [0] + [FULL_MASK] * 539
    d_bad[1] = 1 << 0
    d_bad[2] = 1 << 0
    r_bad = propagate_fixed_domains(d_bad, 539)
    assert r_bad["trivial_unsat"], "Expected 1+1=2 contradiction!"
    # (b) {3: c0, 5: c0} must forbid c0 on 2, 6, 8, 10!
    d_ok = [0] + [FULL_MASK] * 539
    d_ok[3] = 1 << 0
    d_ok[5] = 1 << 0
    t_p0 = time.monotonic()
    r_ok = propagate_fixed_domains(d_ok, 539)
    p_ms = (time.monotonic() - t_p0) * 1000.0
    assert not r_ok["trivial_unsat"]
    for x_chk in (2, 6, 8, 10):
        assert (r_ok["dom"][x_chk] & 1) == 0, f"Expected c0 pruned on {x_chk}!"
    # (c) Must never falsely prune a real verified N=538 c=0 solution!
    c538_true, _ = load_coloring(PROJECT_ROOT / "seeds" / "s6_538.txt", max_colors=6)
    d_538 = [0] + [FULL_MASK] * 538
    for x in range(1, 539, 4):
        d_538[x] = 1 << (c538_true[x - 1] - 1)
    r_538 = propagate_fixed_domains(d_538, 538)
    assert not r_538["trivial_unsat"]
    for x in range(1, 539):
        assert (r_538["dom"][x] >> (c538_true[x - 1] - 1)) & 1, f"True color falsely pruned at x={x}!"
    print(f"  OK propagate_fixed_domains EXACT in {p_ms:.2f}ms (1+1=2 caught, {{3,5}}->{{2,6,8,10}} pruned, 538 truth preserved, ebv={r_538['eff_branch_vars']}, free={r_538['eff_free_nodes']})", flush=True)

    print("[4J-SELFTEST] 2. REAL c=1 -> c=0 Surgical 2-Color-Block LNS Repair on N=538 (eff_branch_vars in [1150..1650])...", flush=True)
    seen_p: set[str] = set()
    orbits: set[str] = set()
    basins, _ = load_lns_pool(seen_p, orbits, live_mode=False)
    core = select_core_lns(basins, max_core=220)

    # First verify our 2-Color-Block LNS produces valid non-avalanche [1150..1650] candidates directly on pool c1_n539 basins!
    pool_b = next(b for b in core if b.conflicts[0][2] <= 538)
    pool_cand = make_j1_lns_pure_candidate(
        pool_b.arr0, pool_b.uid, pool_b.conflicts[0], pool_b.best_m, set(),
        random.Random(4101), ebv_lo=1150, ebv_hi=1650, min_free_nodes=280, target_n=539, wave_label="J1_POOL_CHK",
    )
    assert pool_cand is not None and 1150 <= pool_cand.eff_branch_vars <= 1650 and pool_cand.eff_free_nodes >= 280
    print(
        f"  OK Pool N=539 LNS calibration ({pool_b.source}, M={pool_b.best_m}): N_fix={pool_cand.n_fix} "
        f"ebv={pool_cand.eff_branch_vars} free={pool_cand.eff_free_nodes} (ZERO percolation avalanche!)",
        flush=True,
    )

    # Now perform a real c=1 -> c=0 LNS repair on N=538 (starting from genuine c=1 conflict (49, 201, 250) on 1..538)!
    s538_arr = np.asarray(c538_true, dtype=np.uint8) - 1
    arr_c1 = None
    cf_c1 = None
    for x in range(250, 300):
        orig = int(s538_arr[x - 1])
        for c_alt in range(6):
            if c_alt == orig:
                continue
            tmp = s538_arr.copy()
            tmp[x - 1] = c_alt
            cs = find_schur_conflicts((tmp + 1).tolist())
            if len(cs) == 1:
                arr_c1 = tmp
                cf_c1 = cs[0]
                break
        if arr_c1 is not None:
            break
    assert arr_c1 is not None and cf_c1 is not None
    assert len(find_schur_conflicts((arr_c1 + 1).tolist())) == 1

    repaired_res = None
    repaired_cand = None
    for attempt in range(1, 6):
        cand = make_j1_lns_pure_candidate(
            arr_c1, "s6_538_c1_probe", cf_c1, 539, set(),
            random.Random(4100 + attempt), ebv_lo=1150, ebv_hi=1650, min_free_nodes=280, target_n=538, wave_label="J1_SELFTEST",
        )
        if cand is None:
            continue
        assert 1150 <= cand.eff_branch_vars <= 1650 and cand.eff_free_nodes >= 280
        res = _tier1_worker(
            {
                "cid": cand.cid, "wave_group": "J1_LNS_PURE", "wave": "J1_SELFTEST", "target_n": 538,
                "dom_masks": cand.dom_masks, "dom_hash": cand.dom_hash, "avg_dom": cand.avg_dom,
                "wildcards": cand.eff_free_nodes, "parents": cand.parents, "meta": cand.meta,
                "solver": "cadical", "timeout_sec": 25.0, "seed": 4100 + attempt,
            }
        )
        if res["status"] == "SAT" and res.get("coloring") is not None:
            repaired_res = res
            repaired_cand = cand
            break
    assert repaired_res is not None and repaired_cand is not None, "Failed to repair c=1 -> c=0 on N=538!"
    col538 = repaired_res["coloring"]
    assert len(find_schur_conflicts(col538)) == 0
    changed_nodes = sum(1 for a, b in zip((arr_c1 + 1).tolist(), col538) if a != b)
    with tempfile.TemporaryDirectory(prefix="f4j_vfy_") as td:
        vf = Path(td) / "repaired538_4j.txt"
        vf.write_text(" ".join(str(c) for c in col538) + "\n", encoding="utf-8")
        dv = double_verify(vf, expected_n=538, max_colors=6, count_all=True)
        assert dv.get("ok"), f"Double verify failed: {dv}"
    print(
        f"  OK REPAIRED c=1 -> c=0 on N=538! orig_conf={cf_c1[:3]} | N_fix={repaired_cand.n_fix} "
        f"eff_branch_vars={repaired_cand.eff_branch_vars} eff_free_nodes={repaired_cand.eff_free_nodes} "
        f"rebuilt_nodes={changed_nodes}/538 vars={repaired_res['num_vars']} cls={repaired_res['num_clauses']} "
        f"wall={repaired_res['wall_sec']}s (verify.py + ./src/verify c=0 PASS!)",
        flush=True,
    )

    print("[4J-SELFTEST] 3. Verifying J1/J2/J3 batch generation & exact 2:2:1 RR (15 pops -> 6:6:3)...", flush=True)
    q1, q2, q3 = generate_j_batch(core, set(), seed=41099, n_j1=8, n_j2=8, n_j3=5)
    assert len(q1) >= 6 and len(q2) >= 6 and len(q3) >= 3, f"Batch sizes too small: {len(q1)},{len(q2)},{len(q3)}"
    qs = {"J1_LNS_PURE": list(q1), "J2_LNS_HYBRID": list(q2), "J3_CROSS_WIDE": list(q3)}
    cnts = {"J1_LNS_PURE": 0, "J2_LNS_HYBRID": 0, "J3_CROSS_WIDE": 0}
    for i in range(15):
        g = RR_221[i % 5]
        cnts[qs[g].pop(0).wave_group] += 1
    assert cnts == {"J1_LNS_PURE": 6, "J2_LNS_HYBRID": 6, "J3_CROSS_WIDE": 3}, f"2:2:1 mismatch {cnts}"
    print(
        f"  OK 2:2:1 RR EXACT: {cnts} | J1 sample(N_fix={q1[0].n_fix}, ebv={q1[0].eff_branch_vars}, free={q1[0].eff_free_nodes}) | "
        f"J2 sample(N_fix={q2[0].n_fix}, ebv={q2[0].eff_branch_vars}, axes={q2[0].meta['axes']}) | "
        f"J3 sample(axes={q3[0].meta['axes']}, avg={q3[0].avg_dom})",
        flush=True,
    )
    print(f"PASS_4J_LNS_REPAIR_538_C0 elapsed={time.monotonic()-t0:.2f}s", flush=True)
    return 0


# =============================================================================
# 6. Main Autonomous Loop (12c, 2:2:1 RR, Per-Wave Auto-Tuner, NO 426v!)
# =============================================================================

def main() -> int:
    ap = argparse.ArgumentParser(description="Front J-A: Fixed-Pair Propagation-Calibrated LNS SAT (2:2:1 RR)")
    ap.add_argument("--cpus", type=int, default=12)
    ap.add_argument("--tier1-timeout", type=float, default=180.0)
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()

    if args.selftest:
        return run_selftest()

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    cpus = max(2, int(args.cpus))
    rng = random.Random(4102026)

    print("[FrontJ-A] Initializing Phase 4J Propagation-Calibrated LNS SAT (2:2:1 RR, Per-Wave Auto-Tuner)...", flush=True)

    prev_t1 = read_jsonl(JA_T1_LOG)
    prev_t2 = read_jsonl(JA_T2_LOG)
    seen_dom_hashes: set[str] = {str(r["dom_hash"]) for r in prev_t1 if r.get("dom_hash")}
    t2_done_hashes: set[str] = {str(r["dom_hash"]) for r in prev_t2 if r.get("dom_hash")}

    seen_539_paths: set[str] = set()
    orbits_539: set[str] = set()
    all_539, st539 = load_lns_pool(seen_539_paths, orbits_539, live_mode=False)
    core_539 = select_core_lns(all_539, max_core=220)

    # Per-wave Auto-Tuner state (separate for J1_LNS_PURE and J2_LNS_HYBRID!)
    bands: dict[str, list[int]] = {
        "J1_LNS_PURE": [1150, 1650],
        "J2_LNS_HYBRID": [1200, 1700],
    }
    tuner_windows: dict[str, list[tuple[str, float]]] = {"J1_LNS_PURE": [], "J2_LNS_HYBRID": []}
    tuner_history: list[dict[str, Any]] = read_jsonl(JA_TUNER_LOG)[-10:]
    # Restore latest tuned bands if resuming after Watchdog restart
    for ev in tuner_history:
        w = ev.get("wave")
        if w in bands and isinstance(ev.get("new_band"), list) and len(ev["new_band"]) == 2:
            bands[w] = [int(ev["new_band"][0]), int(ev["new_band"][1])]

    batch_cycle = 1
    q1, q2, q3 = generate_j_batch(
        core_539, seen_dom_hashes, seed=80001,
        j1_band=(bands["J1_LNS_PURE"][0], bands["J1_LNS_PURE"][1]),
        j2_band=(bands["J2_LNS_HYBRID"][0], bands["J2_LNS_HYBRID"][1]),
        n_j1=120, n_j2=120, n_j3=60,
    )
    queues: dict[str, list[JCandidate]] = {"J1_LNS_PURE": q1, "J2_LNS_HYBRID": q2, "J3_CROSS_WIDE": q3}
    surv_buckets: dict[str, list[JCandidate]] = {"J1_LNS_PURE": [], "J2_LNS_HYBRID": [], "J3_CROSS_WIDE": []}

    t1_counts = {"total": len(prev_t1), "UNSAT": 0, "TIMEOUT": 0, "SAT": 0}
    grp_counts: dict[str, dict[str, int]] = {
        g: {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0, "fast_unsat_30s": 0}
        for g in ("J1_LNS_PURE", "J2_LNS_HYBRID", "J3_CROSS_WIDE")
    }
    for r in prev_t1:
        stv = str(r.get("status", ""))
        if stv in t1_counts:
            t1_counts[stv] += 1
        g = str(r.get("wave_group", "J1_LNS_PURE"))
        if g in grp_counts:
            grp_counts[g]["total"] += 1
            if stv in grp_counts[g]:
                grp_counts[g][stv] += 1
            if stv == "UNSAT" and float(r.get("wall_sec", 999)) < 30.0:
                grp_counts[g]["fast_unsat_30s"] += 1

    t2_results = list(prev_t2)
    recent_t1: list[dict[str, Any]] = []
    live_ingested_4j = 0
    task_seq = len(prev_t1)
    t1_rr_idx = 0
    t2_rr_idx = 0

    print(
        f"[FrontJ-A] READY! 539_pool={st539} (core={len(core_539)}, distinct_axes={len({b.best_m for b in core_539})}) | "
        f"Bands: J1={bands['J1_LNS_PURE']} J2={bands['J2_LNS_HYBRID']} | Queues: J1={len(q1)} J2={len(q2)} J3={len(q3)}",
        flush=True,
    )

    summary_state: dict[str, Any] = {
        "active_stage": "JA_INIT",
        "batch_cycle": batch_cycle,
        "distinct_axes_core": len({b.best_m for b in core_539}),
        "auto_tuner_bands": {k: list(v) for k, v in bands.items()},
        "auto_tuner_history": tuner_history[-8:],
        "live_ingested_4j_basins": 0,
        "queues_remaining": {g: len(queues[g]) for g in ("J1_LNS_PURE", "J2_LNS_HYBRID", "J3_CROSS_WIDE")},
        "t1_counts": t1_counts,
        "grp_counts": grp_counts,
        "survivors_by_group": {"J1_LNS_PURE": 0, "J2_LNS_HYBRID": 0, "J3_CROSS_WIDE": 0},
        "t2_done": len(t2_results),
        "t2_unsat": sum(1 for r in t2_results if r["status"] == "UNSAT"),
        "t2_timeout": sum(1 for r in t2_results if r["status"] == "TIMEOUT"),
        "t2_results": t2_results[-15:],
        "active_painless": None,
        "recent_t1": [],
    }
    update_live(summary_state)

    def check_auto_tuner(wave_g: str, status: str, wall_sec: float) -> None:
        if wave_g not in tuner_windows:
            return
        win = tuner_windows[wave_g]
        win.append((status, wall_sec))
        if len(win) < 20:
            return
        fast_unsat = sum(1 for st, w in win if st == "UNSAT" and w < 30.0)
        to_cnt = sum(1 for st, _ in win if st == "TIMEOUT")
        fast_r = fast_unsat / 20.0
        to_r = to_cnt / 20.0
        old_b = list(bands[wave_g])
        action = "HOLD"
        if fast_r >= 0.85:
            new_lo = min(1550, old_b[0] + 120)
            new_hi = min(2050, old_b[1] + 120)
            if [new_lo, new_hi] != old_b:
                bands[wave_g] = [new_lo, new_hi]
                action = "WIDEN_+120"
        elif to_r >= 0.75:
            new_lo = max(850, old_b[0] - 100)
            new_hi = max(1350, old_b[1] - 100)
            if [new_lo, new_hi] != old_b:
                bands[wave_g] = [new_lo, new_hi]
                action = "NARROW_-100"

        ev = {
            "ts": time.time(),
            "utc": _now_iso(),
            "wave": wave_g,
            "fast_unsat_20": fast_unsat,
            "timeout_20": to_cnt,
            "action": action,
            "old_band": old_b,
            "new_band": list(bands[wave_g]),
        }
        append_log(JA_TUNER_LOG, ev)
        tuner_history.append(ev)
        win.clear()
        print(
            f"[FrontJ-A][AUTO-TUNER {wave_g}] fast_unsat={fast_unsat}/20 timeout={to_cnt}/20 -> {action} {old_b} -> {bands[wave_g]}",
            flush=True,
        )
        # If band changed, purge out-of-band queued items for that wave so the new calibration takes effect immediately!
        if action != "HOLD":
            lo_b, hi_b = bands[wave_g]
            queues[wave_g] = [c for c in queues[wave_g] if lo_b <= c.eff_branch_vars <= hi_b]
        summary_state["auto_tuner_bands"] = {k: list(v) for k, v in bands.items()}
        summary_state["auto_tuner_history"] = tuner_history[-8:]

    def refresh_live_4j() -> None:
        nonlocal live_ingested_4j
        new_b, _ = load_lns_pool(seen_539_paths, orbits_539, live_mode=True)
        if not new_b:
            return
        by_ax: dict[int, list[LnsBasin]] = {}
        for b in core_539:
            by_ax.setdefault(b.best_m, []).append(b)
        mid_stars = [b for b in core_539 if b.best_m <= 561] or core_539

        for nb in new_b:
            all_539.insert(0, nb)
            core_539.insert(0, nb)
            by_ax.setdefault(nb.best_m, []).insert(0, nb)
            if len(core_539) > 260:
                core_539.pop()
            live_ingested_4j += 1

            # 1. Inject fresh J1_LNS_PURE_LIVE straight to front!
            j1_new: list[JCandidate] = []
            for _ in range(28):
                if len(j1_new) >= 10:
                    break
                c = make_j1_lns_pure_candidate(
                    nb.arr0, nb.uid, nb.conflicts[0], nb.best_m, seen_dom_hashes, rng,
                    ebv_lo=bands["J1_LNS_PURE"][0], ebv_hi=bands["J1_LNS_PURE"][1],
                    min_free_nodes=280, target_n=539, wave_label="J1_LNS_LIVE",
                )
                if c is not None:
                    j1_new.append(c)
            if j1_new:
                j1_new.sort(key=lambda c: c.eff_branch_vars)
                queues["J1_LNS_PURE"] = j1_new + queues["J1_LNS_PURE"]

            # 2. Inject fresh J2_LNS_HYBRID_LIVE pairing nb with distinct-axis stars!
            j2_new: list[JCandidate] = []
            for _ in range(36):
                if len(j2_new) >= 10:
                    break
                partner = rng.choice(mid_stars if nb.best_m >= 565 else core_539)
                c = make_j2_lns_hybrid_candidate(
                    nb, partner, seen_dom_hashes, rng,
                    ebv_lo=bands["J2_LNS_HYBRID"][0], ebv_hi=bands["J2_LNS_HYBRID"][1],
                    min_free_nodes=280, target_n=539, wave_label="J2_HYBRID_LIVE",
                )
                if c is not None:
                    j2_new.append(c)
            if j2_new:
                j2_new.sort(key=lambda c: c.eff_branch_vars)
                queues["J2_LNS_HYBRID"] = j2_new + queues["J2_LNS_HYBRID"]

            # 3. Inject fresh J3_CROSS_WIDE_LIVE!
            j3_new: list[JCandidate] = []
            all_axes = sorted(by_ax.keys())
            for _ in range(35):
                if len(j3_new) >= 5 or len(all_axes) < 3:
                    break
                k = rng.choice((4, 4, 5))
                chosen = [nb]
                used_ax = {nb.best_m}
                used_cn = set(nb.conf_nodes)
                used_id = {nb.uid}
                oax = [m for m in all_axes if m != nb.best_m]
                rng.shuffle(oax)
                for m in oax:
                    if len(chosen) >= k:
                        break
                    for cb in by_ax[m][:6]:
                        if cb.uid not in used_id and not (cb.conf_nodes & used_cn):
                            chosen.append(cb)
                            used_ax.add(cb.best_m)
                            used_cn |= cb.conf_nodes
                            used_id.add(cb.uid)
                            break
                if len(chosen) == k and len(used_ax) >= 3:
                    c = make_j3_cross_wide_candidate(chosen, seen_dom_hashes, rng, wave_label="J3_WIDE_LIVE")
                    if c is not None:
                        j3_new.append(c)
            if j3_new:
                j3_new.sort(key=lambda c: c.eff_branch_vars)
                queues["J3_CROSS_WIDE"] = j3_new + queues["J3_CROSS_WIDE"]

            print(
                f"[FrontJ-A][LIVE_4J] {nb.source} M={nb.best_m} pal={nb.best_pal:.4f} conf={nb.conflicts[0][:3]} "
                f"at_wide={nb.is_antitwin_or_wide} -> +J1={len(j1_new)} +J2={len(j2_new)} +J3={len(j3_new)}",
                flush=True,
            )
        summary_state["distinct_axes_core"] = len({b.best_m for b in core_539})

    def ensure_queues() -> None:
        nonlocal batch_cycle
        if any(len(queues[g]) == 0 for g in ("J1_LNS_PURE", "J2_LNS_HYBRID", "J3_CROSS_WIDE")):
            batch_cycle += 1
            seed_v = 85000 + batch_cycle * 149 + rng.randint(1, 9999)
            n1, n2, n3 = generate_j_batch(
                core_539, seen_dom_hashes, seed=seed_v,
                j1_band=(bands["J1_LNS_PURE"][0], bands["J1_LNS_PURE"][1]),
                j2_band=(bands["J2_LNS_HYBRID"][0], bands["J2_LNS_HYBRID"][1]),
                n_j1=(120 if not queues["J1_LNS_PURE"] else 0),
                n_j2=(120 if not queues["J2_LNS_HYBRID"] else 0),
                n_j3=(60 if not queues["J3_CROSS_WIDE"] else 0),
            )
            queues["J1_LNS_PURE"].extend(n1)
            queues["J2_LNS_HYBRID"].extend(n2)
            queues["J3_CROSS_WIDE"].extend(n3)
            print(
                f"[FrontJ-A][REFILL C{batch_cycle}] J1={len(queues['J1_LNS_PURE'])}({bands['J1_LNS_PURE']}) "
                f"J2={len(queues['J2_LNS_HYBRID'])}({bands['J2_LNS_HYBRID']}) J3={len(queues['J3_CROSS_WIDE'])}",
                flush=True,
            )

    def pop_t1() -> JCandidate | None:
        nonlocal t1_rr_idx
        ensure_queues()
        for _ in range(5):
            g = RR_221[t1_rr_idx % 5]
            t1_rr_idx += 1
            if queues[g]:
                return queues[g].pop(0)
        for g in ("J1_LNS_PURE", "J2_LNS_HYBRID", "J3_CROSS_WIDE"):
            if queues[g]:
                return queues[g].pop(0)
        return None

    def pop_t2(max_take: int = 2) -> list[JCandidate]:
        nonlocal t2_rr_idx
        picked: list[JCandidate] = []
        for g in ("J1_LNS_PURE", "J2_LNS_HYBRID", "J3_CROSS_WIDE"):
            surv_buckets[g].sort(key=lambda c: c.eff_branch_vars)
        while len(picked) < max_take and any(surv_buckets.values()):
            found = False
            for _ in range(5):
                g = RR_221[t2_rr_idx % 5]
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
            refresh_live_4j()
            last_refresh = time.monotonic()

        summary_state["active_stage"] = "JA_TIER1_12W_LNS"
        summary_state["batch_cycle"] = batch_cycle
        update_live(summary_state)

        in_flight: dict[Any, JCandidate] = {}
        burst_done = 0
        trigger_t2 = False
        burst_cap = 35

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
                        "wildcards": cand.eff_free_nodes,
                        "parents": cand.parents,
                        "meta": cand.meta,
                        "solver": solver,
                        "timeout_sec": args.tier1_timeout,
                        "seed": 60000 + task_seq,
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
                        print(f"[FrontJ-A][T1] ERROR {cand.cid}: {exc}", flush=True)
                        continue

                    col = res.pop("coloring", None)
                    res["eff_branch_vars"] = cand.eff_branch_vars
                    res["eff_free_nodes"] = cand.eff_free_nodes
                    res["n_fix"] = cand.n_fix
                    res["ts"] = time.time()
                    st_v = res["status"]

                    t1_counts["total"] += 1
                    t1_counts[st_v] = t1_counts.get(st_v, 0) + 1
                    gc = grp_counts[cand.wave_group]
                    gc["total"] += 1
                    gc[st_v] = gc.get(st_v, 0) + 1
                    if st_v == "UNSAT" and res["wall_sec"] < 30.0:
                        gc["fast_unsat_30s"] += 1
                    burst_done += 1

                    if st_v == "SAT" and col is not None:
                        rec = check_and_record_candidate(col, k=6, source=f"front_ja_t1_{cand.cid}", meta=res)
                        res["record"] = rec
                        append_log(JA_T1_LOG, res)
                        summary_state["active_stage"] = "RECORD_FOUND"
                        summary_state["t1_counts"] = t1_counts
                        update_live(summary_state)
                        print(f"[FrontJ-A][T1] !!! DOUBLE-VERIFIED WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)
                        return 0

                    append_log(JA_T1_LOG, res)
                    check_auto_tuner(cand.wave_group, st_v, float(res["wall_sec"]))

                    recent_t1.append(
                        {
                            "cid": cand.cid,
                            "grp": cand.wave_group,
                            "ebv": cand.eff_branch_vars,
                            "free": cand.eff_free_nodes,
                            "n_fix": cand.n_fix,
                            "avg_dom": cand.avg_dom,
                            "solver": res["solver"],
                            "status": st_v,
                            "wall_sec": res["wall_sec"],
                        }
                    )
                    recent_t1 = recent_t1[-25:]

                    if st_v == "TIMEOUT" and cand.dom_hash not in t2_done_hashes:
                        surv_buckets[cand.wave_group].append(cand)
                        print(
                            f"[FrontJ-A][SURV {cand.wave_group}] {cand.cid} ebv={cand.eff_branch_vars} free={cand.eff_free_nodes} "
                            f"n_fix={cand.n_fix} {res['solver']} survived {res['wall_sec']}s!",
                            flush=True,
                        )
                    elif t1_counts["total"] % 6 == 0 or res["wall_sec"] >= 30.0:
                        print(
                            f"[FrontJ-A][T1 #{t1_counts['total']} {cand.wave_group}] {cand.cid} "
                            f"ebv={cand.eff_branch_vars} n_fix={cand.n_fix} {res['solver']} -> {st_v} ({res['wall_sec']}s)",
                            flush=True,
                        )

                    if time.monotonic() - last_refresh >= 40.0:
                        refresh_live_4j()
                        last_refresh = time.monotonic()

                    tot_survs = sum(len(surv_buckets[g]) for g in ("J1_LNS_PURE", "J2_LNS_HYBRID", "J3_CROSS_WIDE"))
                    if (burst_done >= 20 and tot_survs >= 2) or burst_done >= burst_cap:
                        trigger_t2 = True

                    summary_state.update(
                        {
                            "live_ingested_4j_basins": live_ingested_4j,
                            "queues_remaining": {g: len(queues[g]) for g in ("J1_LNS_PURE", "J2_LNS_HYBRID", "J3_CROSS_WIDE")},
                            "t1_counts": t1_counts,
                            "grp_counts": grp_counts,
                            "survivors_by_group": {g: len(surv_buckets[g]) for g in ("J1_LNS_PURE", "J2_LNS_HYBRID", "J3_CROSS_WIDE")},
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
                                    "wildcards": nxt.eff_free_nodes,
                                    "parents": nxt.parents,
                                    "meta": nxt.meta,
                                    "solver": solver,
                                    "timeout_sec": args.tier1_timeout,
                                    "seed": 60000 + task_seq,
                                },
                            )
                            in_flight[nfut] = nxt

        # --- Tier-2 Balanced 2:2:1 PaInleSS on Top 2 Survivors (Lowest eff_branch_vars First!) ---
        if not world_record_found():
            batch_survs = pop_t2(max_take=2)
            for idx, s in enumerate(batch_survs):
                t2_done_hashes.add(s.dom_hash)
                summary_state["survivors_by_group"] = {g: len(surv_buckets[g]) for g in ("J1_LNS_PURE", "J2_LNS_HYBRID", "J3_CROSS_WIDE")}
                mix = "kc" if ((len(t2_results) + idx) % 2 == 0) else "kcl"
                hit = run_painless_t2(s, cpus=cpus, mix=mix, results_list=t2_results, summary_state=summary_state)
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
