#!/usr/bin/env python3
"""Front L-A (12 Cores, Phase 4L): Elite Mirrorless 2-Block (10-Pair) + NEW 1-Block Union Bridge + Deep-Asym Cross SAT.

Architecture (3 : 2 : 1 Weighted Round-Robin in BOTH Tier 1 & Tier 2; K2_3BLOCK, J2, Soft-Melt, 426v REMOVED!):
  - Mandatory Pre-Propagation Gate (`propagate_fixed_domains`, < 1 ms) on 1-indexed dom_masks[1..N].
  - Independent Per-Wave Auto-Tuners (every 20 Tier-1 runs per wave):
      * L1_2BLOCK_ASYM:  initial [1220..1480] | >=85% <30s UNSAT -> +100 (max [1520..1780]) | >=75% 180s TO -> -90 (min [950..1210])
      * L2_1BLOCK_UNION: initial [1240..1540] | >=85% <30s UNSAT -> +100 (max [1540..1840]) | >=75% 180s TO -> -90 (min [970..1270])
  - 3 Waves (L1 : L2 : L3 = 3 : 2 : 1):
      * L1_2BLOCK_ASYM (50%): 85% elite low-pal (<0.85) / broken-trap / live 4l basins + 15% diverse 4k_ls;
        systematic C(5,2)=10 clean-color-pair cursor per star basin; [1..S] (S in [20..30]) + conflict 1-hop free;
        ebv in L1 band [1220..1480], eff_free_nodes >= 280.
      * L2_1BLOCK_UNION (33% — FIRST TIME!): Pin ONLY 1 clean color class (N_fix in [65..105], [1..28] & conflict 1-hop
        protected) from an elite low-pal anchor A -> 5 FULL colors free, ZERO 3-color avalanche! On outer free nodes
        (outside [1..32] + conflict 1-hop), binary-search narrowing fraction using Hungarian-aligned union of A + 2..3
        low-pal/distinct-axis partner basins to hit exact ebv in L2 band [1240..1540], eff_free_nodes >= 320!
      * L3_CROSS_DEEP_ASYM (17%): >= 3 (pref 4) disjoint-conflict basins with MANDATORY >= 2 elite (pal < 0.85 or
        broken trap from 4k_ls/4l), Hungarian aligned, avg_dom in [3.18..3.50], propagation-verified.
  - One-Time 40m (2400s) Deepening of Phase 4K's First Mirrorless 28m Survivor (`K1_LIVE_LS_fbbc3b17ac`, exact_hash=True)
    once after first 36 T1 scans, NEVER repeated!
  - Tier 2 (12c PaInleSS kc/kcl, 3:2:1 RR, lowest ebv first):
      ebv <= 1300 -> 24m (1440s) | 1300 < ebv <= 1440 -> 28m (1680s) | ebv > 1440 -> 24m (1440s).
"""
from __future__ import annotations

import argparse
import json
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
    zm_orbit_signature,
)
from front_h_shifted_sat import INTERIOR_STARS, _tier1_worker, build_bounds_safe_domains
from front_i_cross_axis_sat import best_mirror_axis_wide
from front_j_lns_sat import _conflict_1hop_nodes, propagate_fixed_domains
from record_guard import check_and_record_candidate, world_record_found
from sat_common import (
    CHECKPOINTS_DIR,
    PROJECT_ROOT,
    double_verify,
    find_schur_conflicts,
    load_coloring,
    write_dimacs,
)

LOG_DIR = PROJECT_ROOT / "logs" / "phase4l"
LA_T1_LOG = LOG_DIR / "front_l_a_t1.jsonl"
LA_T2_LOG = LOG_DIR / "front_l_a_t2.jsonl"
LA_DEEP4K_LOG = LOG_DIR / "front_l_a_deep4k.jsonl"
LA_TUNER_LOG = LOG_DIR / "auto_tuner.jsonl"
LA_LIVE = LOG_DIR / "front_l_a_live.json"
DEEP4K_FILE = LOG_DIR / "fbbc3b17ac_40m.json"
EVENTS_4L = LOG_DIR / "c1_4l_events.jsonl"
EVENTS_4K = PROJECT_ROOT / "logs" / "phase4k" / "c1_4k_events.jsonl"

RR_321_L = (
    "L1_2BLOCK_ASYM",
    "L2_1BLOCK_UNION",
    "L1_2BLOCK_ASYM",
    "L2_1BLOCK_UNION",
    "L1_2BLOCK_ASYM",
    "L3_CROSS_DEEP_ASYM",
)
WAVES_L = ("L1_2BLOCK_ASYM", "L2_1BLOCK_UNION", "L3_CROSS_DEEP_ASYM")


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
    _atomic_write_json(LA_LIVE, state)


# =============================================================================
# 1. Elite Deep-Asymmetry Pool Loader
# =============================================================================

@dataclass
class LBasin:
    uid: str
    source: str
    n: int
    arr0: np.ndarray
    conflicts: list[tuple[int, int, int, int]]
    conf_nodes: set[int]
    best_m: int
    best_pal: float
    is_non2x: bool
    is_broken_trap: bool
    is_4l: bool
    is_4k_ls: bool
    is_elite: bool  # best_pal < 0.85 OR is_broken_trap
    priority: int   # 0=4l elite, 1=4k_ls elite, 2=4l other, 3=4k_ls other, 4=stars/legacy


@dataclass
class LCandidate:
    cid: str
    wave_group: str  # "L1_2BLOCK_ASYM" | "L2_1BLOCK_UNION" | "L3_CROSS_DEEP_ASYM"
    wave: str
    target_n: int
    dom_masks: list[int]  # 1-indexed [0, m1..mN], ALREADY propagated via propagate_fixed_domains!
    dom_hash: str
    avg_dom: float
    eff_branch_vars: int
    eff_free_nodes: int
    n_fix: int
    parents: list[str]
    meta: dict[str, Any] = field(default_factory=dict)


def _load_event_meta_map() -> dict[str, dict[str, Any]]:
    mp: dict[str, dict[str, Any]] = {}
    for p in (EVENTS_4K, EVENTS_4L):
        for ev in read_jsonl(p):
            f = ev.get("file", "")
            if f:
                mp[Path(f).name] = ev
    return mp


def load_l_pool(
    seen_paths: set[str],
    orbits_seen: set[str],
    live_mode: bool = False,
) -> tuple[list[LBasin], dict[str, int]]:
    stats = {"scanned": 0, "valid_c1": 0, "zm_dedup_dropped": 0, "new_basins": 0, "elite_loaded": 0, "skipped_race": 0}
    out: list[LBasin] = []
    ev_meta = _load_event_meta_map()

    if live_mode:
        paths = sorted(CHECKPOINTS_DIR.glob("c1_n539_4l_*.txt"), key=lambda p: p.stat().st_mtime, reverse=True)
    else:
        # Prioritize 4l -> 4k_ls -> other (keeps startup fast & guarantees 100% of elite deep-asymmetry basins loaded!)
        p_4l = sorted(CHECKPOINTS_DIR.glob("c1_n539_4l_*.txt"), key=lambda p: p.stat().st_mtime, reverse=True)
        p_4k = sorted(CHECKPOINTS_DIR.glob("c1_n539_4k_ls_*.txt"), key=lambda p: p.stat().st_mtime, reverse=True)
        p_oth = [
            p for p in sorted(CHECKPOINTS_DIR.glob("c1_n539_*.txt"), key=lambda p: p.stat().st_mtime, reverse=True)
            if "_4l_" not in p.name and "_4k_ls_" not in p.name
        ]
        paths = p_4l + p_4k + p_oth[:350]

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

        ev = ev_meta.get(p.name)
        if ev and "best_M" in ev and "best_pal" in ev:
            best_m = int(ev["best_M"])
            best_pal = float(ev["best_pal"])
        else:
            best_m, best_pal = best_mirror_axis_wide(arr0, 528, 625)

        is_n2 = confs[0][0] != confs[0][1]
        is_ct = bool(is_n2 and (confs[0][1] + confs[0][2] == best_m))
        is_brk = bool(is_n2 and not is_ct)
        is_4l = "_4l_" in p.name
        is_4k_ls = "_4k_ls_" in p.name
        is_elite = bool(best_pal < 0.85 or is_brk)

        if is_4l and is_elite:
            prio = 0
        elif is_4k_ls and is_elite:
            prio = 1
        elif is_4l:
            prio = 2
        elif is_4k_ls:
            prio = 3
        else:
            prio = 4

        out.append(
            LBasin(
                uid=p.stem,
                source=p.name,
                n=539,
                arr0=arr0,
                conflicts=confs,
                conf_nodes={confs[0][0], confs[0][1], confs[0][2]},
                best_m=best_m,
                best_pal=best_pal,
                is_non2x=is_n2,
                is_broken_trap=is_brk,
                is_4l=is_4l,
                is_4k_ls=is_4k_ls,
                is_elite=is_elite,
                priority=prio,
            )
        )
        stats["new_basins"] += 1
        if is_elite:
            stats["elite_loaded"] += 1

    out.sort(key=lambda b: (b.priority, b.best_pal, -int(b.is_broken_trap), -int(b.is_non2x)))
    return out, stats


def select_core_l(basins: list[LBasin], max_core: int = 320) -> list[LBasin]:
    chosen: list[LBasin] = []
    used: set[str] = set()
    # 1. Include ALL elite deep-asymmetry basins first (pal < 0.85 OR broken trap)!
    for b in basins:
        if b.is_elite and b.uid not in used and len(chosen) < max_core - 60:
            chosen.append(b)
            used.add(b.uid)
    # 2. Diverse axis coverage from remaining 4l / 4k_ls / legacy
    by_m: dict[int, list[LBasin]] = {}
    for b in basins:
        if b.uid not in used:
            by_m.setdefault(b.best_m, []).append(b)
    for m in sorted(by_m.keys(), reverse=True):
        for b in by_m[m][:4]:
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


def load_deep4k_target() -> LCandidate | None:
    """Load Phase 4K's first mirrorless 28m survivor (K1_LIVE_LS_fbbc3b17ac) with strict exact_hash=True verification."""
    if not DEEP4K_FILE.exists():
        return None
    try:
        r = json.loads(DEEP4K_FILE.read_text(encoding="utf-8"))
    except Exception:
        return None
    dom = [int(x) for x in r.get("dom_masks", [])]
    if len(dom) != 540:
        return None
    dh = domain_hash(dom, 539)
    if dh != r.get("dom_hash") or not r.get("exact_hash"):
        return None
    pr = propagate_fixed_domains(dom, target_n=539)
    if pr["trivial_unsat"]:
        return None
    return LCandidate(
        cid=f"DEEP4K_{r['cid']}",
        wave_group="L1_2BLOCK_ASYM",
        wave="L1_DEEP4K_40M",
        target_n=539,
        dom_masks=pr["dom"],
        dom_hash=dh,
        avg_dom=pr["avg_dom"],
        eff_branch_vars=pr["eff_branch_vars"],
        eff_free_nodes=pr["eff_free_nodes"],
        n_fix=int(r.get("n_fix", pr["eff_fixed_nodes"])),
        parents=list(r.get("parents", [])),
        meta={**dict(r.get("meta", {})), "orig_cid": r["cid"], "exact_hash": True, "deep_4k": True},
    )


# =============================================================================
# 2. Wave Generators: L1_2BLOCK_ASYM (50%), L2_1BLOCK_UNION (33%), L3_CROSS_DEEP_ASYM (17%)
# =============================================================================

def _all_10_clean_pairs(arr0: np.ndarray, conf_col: int, target_n: int) -> list[tuple[int, int]]:
    other = sorted([c for c in range(6) if c != conf_col], key=lambda c: -int(np.sum(arr0[:target_n] == c)))
    pairs: list[tuple[int, int]] = []
    for i in range(len(other)):
        for j in range(i + 1, len(other)):
            pairs.append((other[i], other[j]))
    return pairs  # exactly C(5,2) = 10 pairs!


def make_l1_2block_asym_candidate(
    arr0: np.ndarray,
    uid: str,
    conf: tuple[int, int, int, int],
    best_m: int,
    best_pal: float,
    seen_hashes: set[str],
    rng: random.Random,
    pair_cursor: dict[str, int] | None = None,
    ebv_lo: int = 1220,
    ebv_hi: int = 1480,
    min_free_nodes: int = 280,
    target_n: int = 539,
    wave_label: str = "L1_2BLOCK_ASYM",
) -> LCandidate | None:
    """Elite Mirrorless 2-Block Surgery with Systematic C(5,2)=10 Clean-Color-Pair Tracking!"""
    conf_col = int(arr0[conf[0] - 1])
    pairs10 = _all_10_clean_pairs(arr0, conf_col, target_n)
    if pair_cursor is not None:
        pidx = pair_cursor.get(uid, 0) % 10
        pair_cursor[uid] = pair_cursor.get(uid, 0) + 1
    else:
        pidx = rng.randrange(10)

    s_back = rng.randint(20, 30)
    protected = _conflict_1hop_nodes(conf, best_m, target_n)
    protected.update(range(1, min(s_back + 1, target_n + 1)))
    if best_pal >= 0.78:
        mid = best_m // 2
        protected.update(range(max(1, mid - 12), min(target_n, mid + 12) + 1))

    # Try selected systematic pair first; if that pair is too small to reach ebv_hi without spilling, rotate to next pair
    for shift in range(4):
        c1, c2 = pairs10[(pidx + shift) % 10]
        keep2 = {c1, c2}
        safe_k2: list[int] = []
        for x in range(1, target_n + 1):
            if x not in protected and int(arr0[x - 1]) in keep2:
                safe_k2.append(x)
        if len(safe_k2) < 135:
            continue
        rng.shuffle(safe_k2)

        def eval_nfix(nf: int) -> dict[str, Any]:
            dom = [0] + [FULL_MASK] * target_n
            for x in safe_k2[:nf]:
                dom[x] = 1 << int(arr0[x - 1])
            return propagate_fixed_domains(dom, target_n=target_n)

        goal_ebv = rng.randint(ebv_lo + 15, max(ebv_lo + 15, ebv_hi - 15))
        lo, hi = min(135, len(safe_k2)), min(len(safe_k2), 245)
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
            for delta in (-18, -12, -8, -4, 0, 4, 8, 12, 18):
                nf = max(120, min(len(safe_k2), lo + delta))
                pr = eval_nfix(nf)
                if not pr["trivial_unsat"] and ebv_lo <= pr["eff_branch_vars"] <= ebv_hi and pr["eff_free_nodes"] >= min_free_nodes:
                    err = abs(pr["eff_branch_vars"] - goal_ebv)
                    if best_hit is None or err < best_hit[0]:
                        best_hit = (err, pr, nf)

        if best_hit is not None:
            _, pr, nf = best_hit
            dom_prop = pr["dom"]
            dh = domain_hash(dom_prop, target_n)
            if dh in seen_hashes:
                continue
            seen_hashes.add(dh)
            return LCandidate(
                cid=f"{wave_label}_{dh[:10]}",
                wave_group="L1_2BLOCK_ASYM",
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
                    "best_pal": round(best_pal, 4),
                    "conf": list(conf[:3]),
                    "s_back": s_back,
                    "pair_idx": (pidx + shift) % 10,
                    "keep2": [c1, c2],
                    "eff_fixed_nodes": pr["eff_fixed_nodes"],
                },
            )
    return None


def make_l2_1block_union_candidate(
    anchor_arr0: np.ndarray,
    anchor_uid: str,
    anchor_conf: tuple[int, int, int, int],
    anchor_m: int,
    anchor_pal: float,
    partner_arrs: list[tuple[str, np.ndarray, tuple[int, int, int, int], int]],
    seen_hashes: set[str],
    rng: random.Random,
    ebv_lo: int = 1240,
    ebv_hi: int = 1540,
    min_free_nodes: int = 320,
    target_n: int = 539,
    wave_label: str = "L2_1BLOCK_UNION",
) -> LCandidate | None:
    """BRAND-NEW 1-Block Freeze + Mirrorless Multi-Basin Union Bridge!
    1. Pins ONLY 1 clean color class (N_fix in [65..105], [1..28] + conflict 1-hop protected) from elite anchor A
       -> 5 FULL colors remain free (ZERO 3-color percolation avalanche!).
    2. Keeps [1..32] + conflict 1-hop neighborhoods 100% 6-color free.
    3. On outer free nodes, computes union mask U[x] from A + Hungarian-aligned 2..3 low-pal/distinct-axis partner
       basins, and binary-searches how many outer free nodes take U[x] (vs 6-color) via `propagate_fixed_domains`
       to hit EXACT ebv in [ebv_lo..ebv_hi] and eff_free_nodes >= 320!
    """
    if len(partner_arrs) < 2:
        return None
    conf_col = int(anchor_arr0[anchor_conf[0] - 1])
    other_cols = sorted([c for c in range(6) if c != conf_col], key=lambda c: -int(np.sum(anchor_arr0[:target_n] == c)))

    # Protected from 1-block pinning: [1..28] + anchor conflict 1-hop
    prot_pin = _conflict_1hop_nodes(anchor_conf, anchor_m, target_n)
    prot_pin.update(range(1, min(29, target_n + 1)))

    # Protected 6-color cavity: [1..32] + anchor conflict 1-hop + partner conflict nodes
    prot_6col = set(prot_pin)
    prot_6col.update(range(1, min(33, target_n + 1)))
    for _, _, pconf, _ in partner_arrs:
        prot_6col.update({pconf[0], pconf[1], pconf[2]})

    # Pick 1 clean color class C_f1 with >= 65 safe nodes
    c1_cand = [c for c in other_cols if sum(1 for x in range(1, target_n + 1) if x not in prot_pin and int(anchor_arr0[x - 1]) == c) >= 65]
    if not c1_cand:
        c1_cand = [other_cols[0]]
    c_f1 = rng.choice(c1_cand[:3]) if len(c1_cand) >= 3 and rng.random() < 0.75 else rng.choice(c1_cand)

    safe_c1 = [x for x in range(1, target_n + 1) if x not in prot_pin and int(anchor_arr0[x - 1]) == c_f1]
    rng.shuffle(safe_c1)
    n_fix_target = min(len(safe_c1), rng.randint(65, 105))
    if n_fix_target < 50:
        return None
    fixed_nodes = set(safe_c1[:n_fix_target])

    # Align partners to anchor_arr0[:target_n] via exact Hungarian color alignment
    base_a = anchor_arr0[:target_n]
    aligned_list = [base_a]
    for _, parr, _, _ in partner_arrs:
        al, _ = align_colors_exact(base_a, parr[:target_n])
        aligned_list.append(al)

    # Compute base domain with ONLY 1 clean block pinned!
    base_dom = [0] + [FULL_MASK] * target_n
    for x in fixed_nodes:
        base_dom[x] = 1 << int(base_a[x - 1])

    # Quick sanity check: 1-block alone must never cause trivial_unsat
    pr0 = propagate_fixed_domains(base_dom, target_n=target_n)
    if pr0["trivial_unsat"]:
        return None

    # Build candidate outer free nodes eligible for multi-basin union narrowing U[x] (size 2..4, NEVER singleton!)
    narrow_cands: list[tuple[int, int]] = []  # (x, union_mask)
    for x in range(1, target_n + 1):
        if x in fixed_nodes or x in prot_6col:
            continue
        um = 0
        for al in aligned_list:
            um |= (1 << int(al[x - 1]))
        # Restrict only using genuinely narrowed unions (2..5 colors; if union == singleton, add 1 extra color from anchor neighbors or skip so we NEVER secretly pin extra colors!)
        bc = um.bit_count()
        if 2 <= bc <= 5:
            narrow_cands.append((x, um))
        elif bc == 1:
            # All aligned basins agreed on x — keep as 2-color choice (agreed color + 1 non-f1 alt) rather than a 6-color scattered pin!
            c_ag = um.bit_length() - 1
            alt_choices = [c for c in range(6) if c != c_ag and c != c_f1]
            um2 = um | (1 << rng.choice(alt_choices))
            narrow_cands.append((x, um2))

    if len(narrow_cands) < 100:
        return None
    rng.shuffle(narrow_cands)

    def eval_knarrow(kn: int) -> dict[str, Any]:
        dom = list(base_dom)
        for x, um in narrow_cands[:kn]:
            dom[x] = um
        return propagate_fixed_domains(dom, target_n=target_n)

    goal_ebv = rng.randint(ebv_lo + 15, max(ebv_lo + 15, ebv_hi - 15))
    lo, hi = 40, len(narrow_cands)
    best_hit: tuple[int, dict[str, Any], int] | None = None

    for _ in range(10):
        if lo > hi:
            break
        mid_k = (lo + hi) // 2
        pr = eval_knarrow(mid_k)
        if pr["trivial_unsat"]:
            hi = mid_k - 1
            continue
        ebv = pr["eff_branch_vars"]
        fn = pr["eff_free_nodes"]
        if ebv_lo <= ebv <= ebv_hi and fn >= min_free_nodes:
            err = abs(ebv - goal_ebv)
            if best_hit is None or err < best_hit[0]:
                best_hit = (err, pr, mid_k)
        if ebv > goal_ebv and fn >= min_free_nodes:
            lo = mid_k + 1
        else:
            hi = mid_k - 1

    if best_hit is None:
        for delta in (-24, -16, -8, 0, 8, 16, 24):
            kn = max(20, min(len(narrow_cands), lo + delta))
            pr = eval_knarrow(kn)
            if not pr["trivial_unsat"] and ebv_lo <= pr["eff_branch_vars"] <= ebv_hi and pr["eff_free_nodes"] >= min_free_nodes:
                err = abs(pr["eff_branch_vars"] - goal_ebv)
                if best_hit is None or err < best_hit[0]:
                    best_hit = (err, pr, kn)

    if best_hit is None:
        return None

    _, pr, kn = best_hit
    dom_prop = pr["dom"]
    dh = domain_hash(dom_prop, target_n)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return LCandidate(
        cid=f"{wave_label}_{dh[:10]}",
        wave_group="L2_1BLOCK_UNION",
        wave=wave_label,
        target_n=target_n,
        dom_masks=dom_prop,
        dom_hash=dh,
        avg_dom=pr["avg_dom"],
        eff_branch_vars=pr["eff_branch_vars"],
        eff_free_nodes=pr["eff_free_nodes"],
        n_fix=n_fix_target,
        parents=[anchor_uid] + [pu for pu, _, _, _ in partner_arrs],
        meta={
            "anchor_M": anchor_m,
            "anchor_pal": round(anchor_pal, 4),
            "partner_axes": [pm for _, _, _, pm in partner_arrs],
            "c_f1": c_f1,
            "n_fix_1b": n_fix_target,
            "k_narrow": kn,
            "eff_fixed_nodes": pr["eff_fixed_nodes"],
        },
    )


def make_l3_cross_deep_asym_candidate(
    basins: list[LBasin],
    seen_hashes: set[str],
    rng: random.Random,
    wave_label: str = "L3_CROSS_DEEP_ASYM",
) -> LCandidate | None:
    """Deep-Asymmetry Multi-Axis Family F5: >= 3 (pref 4) disjoint-conflict basins, MANDATORY >= 2 elite (pal < 0.85 or broken), avg_dom in [3.18..3.50]."""
    if len(basins) < 3:
        return None
    n_elite = sum(1 for b in basins if b.is_elite)
    if n_elite < 2:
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

    hint = rng.uniform(3.20, 3.48)
    dom, avg, _ = build_bounds_safe_domains(
        aligned,
        target_n=539,
        conflict_nodes=cnodes,
        min_avg_dom=3.18,
        max_avg_dom=3.50,
        max_extra_wc=70,
        always_open_conflicts=True,
        target_avg_hint=hint,
    )
    if dom is None or not (3.18 <= avg <= 3.50):
        return None
    pr = propagate_fixed_domains(dom, target_n=539)
    if pr["trivial_unsat"]:
        return None
    dom_prop = pr["dom"]
    dh = domain_hash(dom_prop, 539)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return LCandidate(
        cid=f"{wave_label}_{dh[:10]}",
        wave_group="L3_CROSS_DEEP_ASYM",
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
            "axes": [b.best_m for b in basins],
            "pals": [round(b.best_pal, 4) for b in basins],
            "n_elite": n_elite,
            "n_4l": sum(1 for b in basins if b.is_4l),
            "pre_avg_dom": round(avg, 4),
        },
    )


def _pick_weighted_elite(elite: list[LBasin], rng: random.Random) -> LBasin:
    # Favor lowest-pal (<0.70, <0.60), broken traps, and fresh 4l!
    best = rng.choice(elite)
    for _ in range(2):
        cand = rng.choice(elite)
        sc_c = (0.0 if cand.is_4l else 0.08) + cand.best_pal - (0.15 if cand.is_broken_trap else 0.0)
        sc_b = (0.0 if best.is_4l else 0.08) + best.best_pal - (0.15 if best.is_broken_trap else 0.0)
        if sc_c < sc_b:
            best = cand
    return best


def generate_l_batch(
    core: list[LBasin],
    seen_hashes: set[str],
    pair_cursor: dict[str, int],
    seed: int,
    l1_band: tuple[int, int] = (1220, 1480),
    l2_band: tuple[int, int] = (1240, 1540),
    n_l1: int = 150,
    n_l2: int = 100,
    n_l3: int = 50,
) -> tuple[list[LCandidate], list[LCandidate], list[LCandidate]]:
    rng = random.Random(seed)
    elite = [b for b in core if b.is_elite] or core
    div_4k = [b for b in core if b.is_4k_ls or b.is_4l] or core

    # 1. L1_2BLOCK_ASYM (50%: 85% elite + 15% diverse 4k_ls/4l, systematic 10-pair cursor!)
    q1: list[LCandidate] = []
    tries = 0
    while len(q1) < n_l1 and tries < n_l1 * 12:
        tries += 1
        b = _pick_weighted_elite(elite, rng) if rng.random() < 0.85 else rng.choice(div_4k)
        c = make_l1_2block_asym_candidate(
            b.arr0, b.uid, b.conflicts[0], b.best_m, b.best_pal, seen_hashes, rng,
            pair_cursor=pair_cursor, ebv_lo=l1_band[0], ebv_hi=l1_band[1],
            min_free_nodes=280, target_n=539, wave_label="L1_2BLOCK_ASYM",
        )
        if c is not None:
            q1.append(c)
    q1.sort(key=lambda c: c.eff_branch_vars)

    # 2. L2_1BLOCK_UNION (33%: 1 clean block from elite anchor + union of 2..3 low-pal/distinct-axis partners!)
    q2: list[LCandidate] = []
    tries = 0
    while len(q2) < n_l2 and tries < n_l2 * 14:
        tries += 1
        anc = _pick_weighted_elite(elite, rng) if rng.random() < 0.85 else rng.choice(div_4k)
        n_part = rng.choice((2, 2, 3))
        partners = []
        used_ids = {anc.uid}
        used_cn = set(anc.conf_nodes)
        for _ in range(25):
            if len(partners) >= n_part:
                break
            pb = _pick_weighted_elite(elite, rng) if rng.random() < 0.65 else rng.choice(core)
            if pb.uid in used_ids or (pb.conf_nodes & used_cn):
                continue
            partners.append((pb.uid, pb.arr0, pb.conflicts[0], pb.best_m))
            used_ids.add(pb.uid)
            used_cn |= pb.conf_nodes
        if len(partners) >= 2:
            c = make_l2_1block_union_candidate(
                anc.arr0, anc.uid, anc.conflicts[0], anc.best_m, anc.best_pal,
                partners, seen_hashes, rng,
                ebv_lo=l2_band[0], ebv_hi=l2_band[1], min_free_nodes=320, target_n=539, wave_label="L2_1BLOCK_UNION",
            )
            if c is not None:
                q2.append(c)
    q2.sort(key=lambda c: c.eff_branch_vars)

    # 3. L3_CROSS_DEEP_ASYM (17%: >= 3 [pref 4] disjoint-conflict basins, MANDATORY >= 2 elite!)
    q3: list[LCandidate] = []
    tries = 0
    while len(q3) < n_l3 and tries < n_l3 * 30 and len(elite) >= 2:
        tries += 1
        k = rng.choice((3, 4, 4))
        e1 = _pick_weighted_elite(elite, rng)
        chosen = [e1]
        used_id = {e1.uid}
        used_cn = set(e1.conf_nodes)
        # Pick 2nd mandatory elite basin with disjoint conflict
        for _ in range(20):
            e2 = _pick_weighted_elite(elite, rng)
            if e2.uid not in used_id and not (e2.conf_nodes & used_cn):
                chosen.append(e2)
                used_id.add(e2.uid)
                used_cn |= e2.conf_nodes
                break
        if len(chosen) < 2:
            continue
        # Fill remaining 1..2 slots from elite/diverse pool with distinct axes preferred
        used_ax = {b.best_m for b in chosen}
        for _ in range(30):
            if len(chosen) >= k:
                break
            cb = _pick_weighted_elite(elite, rng) if rng.random() < 0.55 else rng.choice(core)
            if cb.uid not in used_id and not (cb.conf_nodes & used_cn) and (cb.best_m not in used_ax or rng.random() < 0.35):
                chosen.append(cb)
                used_id.add(cb.uid)
                used_cn |= cb.conf_nodes
                used_ax.add(cb.best_m)
        if len(chosen) >= 3:
            c = make_l3_cross_deep_asym_candidate(chosen, seen_hashes, rng, wave_label="L3_CROSS_DEEP_ASYM")
            if c is not None:
                q3.append(c)
    q3.sort(key=lambda c: c.eff_branch_vars)

    return q1, q2, q3


# =============================================================================
# 3. PaInleSS 12c Tier-2 & One-Time 40m Deepening Runner
# =============================================================================

def t2_budget_sec(ebv: int, is_deep_4k: bool = False) -> float:
    if is_deep_4k:
        return 2400.0  # 40m one-time deepening for K1_LIVE_LS_fbbc3b17ac
    if ebv <= 1300:
        return 1440.0  # 24m
    if ebv <= 1440:
        return 1680.0  # 28m
    return 1440.0  # 24m


def run_painless_t2(
    cand: LCandidate,
    cpus: int,
    mix: str,
    results_list: list[dict[str, Any]],
    summary_state: dict[str, Any],
    is_deep_4k: bool = False,
) -> bool:
    if world_record_found():
        return True
    meta = build_f5_domain_cnf(cand.dom_masks, 539)
    if meta.get("trivial_unsat"):
        return False
    n_vars = int(meta["num_vars"])
    n_clauses = int(meta["num_clauses"])
    timeout_sec = t2_budget_sec(cand.eff_branch_vars, is_deep_4k=is_deep_4k)

    summary_state["active_stage"] = f"L_DEEP4K_{cand.cid}" if is_deep_4k else f"L_T2_{cand.cid}"
    summary_state["active_painless"] = {
        "cid": cand.cid,
        "wave_group": cand.wave_group,
        "wave": cand.wave,
        "is_deep_4k": is_deep_4k,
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
    tag = "DEEP4K_40M" if is_deep_4k else "T2"
    print(
        f"[FrontL-A][{tag}] START {cpus}c PaInleSS {cand.cid} grp={cand.wave_group} ebv={cand.eff_branch_vars} "
        f"free={cand.eff_free_nodes} n_fix={cand.n_fix} vars={n_vars} cls={n_clauses} mix={mix} t={timeout_sec/60:.0f}m",
        flush=True,
    )
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="f4l_pl_") as td:
        cnf_path = Path(td) / f"{cand.cid}.cnf"
        write_dimacs(cnf_path, n_vars, meta["clauses"])
        p_res = solve_cnf_painless(cnf_path, cpus=cpus, timeout_sec=timeout_sec, solver_mix=mix)
    wall = round(time.monotonic() - t0, 3)
    st = p_res["status"]

    rec_row: dict[str, Any] = {
        "cid": cand.cid,
        "wave_group": cand.wave_group,
        "wave": cand.wave,
        "is_deep_4k": is_deep_4k,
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
        rec = check_and_record_candidate(col, k=6, source=f"front_la_{tag.lower()}_{cand.cid}", meta=rec_row)
        rec_row["record"] = rec
        if rec.get("record_found"):
            hit = True
            summary_state["active_stage"] = "RECORD_FOUND"
            print(f"[FrontL-A][{tag}] !!! DOUBLE-VERIFIED WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)

    append_log(LA_T2_LOG, rec_row)
    if is_deep_4k:
        append_log(LA_DEEP4K_LOG, rec_row)
    results_list.append(rec_row)
    summary_state["active_painless"] = None
    print(f"[FrontL-A][{tag}] DONE {cand.cid}: {st} wall={wall}s", flush=True)
    return hit


# =============================================================================
# 4. Selftest: BOTH L1_2BLOCK_ASYM & L2_1BLOCK_UNION Repair c=1 -> c=0 on N=538!
# =============================================================================

def run_selftest() -> int:
    t0 = time.monotonic()

    print("[4L-SAT-SELFTEST] 1. Loading Elite Deep-Asymmetry Pool & checking K1_LIVE_LS_fbbc3b17ac exact_hash...", flush=True)
    seen_p: set[str] = set()
    orbits: set[str] = set()
    basins, st = load_l_pool(seen_p, orbits, live_mode=False)
    core = select_core_l(basins, max_core=320)
    elite = [b for b in core if b.is_elite]
    assert len(elite) >= 20, f"Expected >=20 elite basins, got {len(elite)}"

    d4k = load_deep4k_target()
    assert d4k is not None and d4k.dom_hash == "fbbc3b17ac79ebd32ac7" and d4k.meta.get("exact_hash") is True, (
        f"Missing or mismatched exact_hash target fbbc3b17ac: {d4k}"
    )
    print(
        f"  OK Pool loaded (elite={len(elite)}, lowest_pal={elite[0].best_pal:.4f} [{elite[0].source}]) | "
        f"Deep4K target exact_hash=True: {d4k.cid} (ebv={d4k.eff_branch_vars}, N_fix={d4k.n_fix}, free={d4k.eff_free_nodes})",
        flush=True,
    )

    print("[4L-SAT-SELFTEST] 2. REAL c=1 -> c=0 Repair on N=538 via BOTH L1_2BLOCK_ASYM and NEW L2_1BLOCK_UNION...", flush=True)
    c538_true, _ = load_coloring(PROJECT_ROOT / "seeds" / "s6_538.txt", max_colors=6)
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

    # 2a. L1_2BLOCK_ASYM repair (ebv in [1220..1480])
    l1_res = l1_cand = None
    pcur: dict[str, int] = {}
    for att in range(1, 10):
        cand = make_l1_2block_asym_candidate(
            arr_c1, "s6_538_c1_probe", cf_c1, 539, 0.70, set(),
            random.Random(4200 + att), pair_cursor=pcur,
            ebv_lo=1220, ebv_hi=1480, min_free_nodes=280, target_n=538, wave_label="L1_SELFTEST",
        )
        if cand is None:
            continue
        res = _tier1_worker(
            {
                "cid": cand.cid, "wave_group": "L1_2BLOCK_ASYM", "wave": "L1_SELFTEST", "target_n": 538,
                "dom_masks": cand.dom_masks, "dom_hash": cand.dom_hash, "avg_dom": cand.avg_dom,
                "wildcards": cand.eff_free_nodes, "parents": cand.parents, "meta": cand.meta,
                "solver": "cadical", "timeout_sec": 15.0, "seed": 4200 + att,
            }
        )
        if res["status"] == "SAT" and res.get("coloring") is not None:
            l1_res, l1_cand = res, cand
            break
    assert l1_res is not None and l1_cand is not None, "L1_2BLOCK_ASYM failed to repair c=1 -> c=0 on N=538!"
    with tempfile.TemporaryDirectory(prefix="f4l_vfy1_") as td:
        vf = Path(td) / "l1_538.txt"
        vf.write_text(" ".join(str(c) for c in l1_res["coloring"]) + "\n", encoding="utf-8")
        dv1 = double_verify(vf, expected_n=538, max_colors=6, count_all=True)
        assert dv1.get("ok"), f"L1 double verify failed: {dv1}"
    l1_chg = sum(1 for a, b in zip((arr_c1 + 1).tolist(), l1_res["coloring"]) if a != b)
    print(
        f"  OK L1_2BLOCK_ASYM REPAIRED c=1 -> c=0 on N=538! conf={cf_c1[:3]} | N_fix={l1_cand.n_fix} "
        f"ebv={l1_cand.eff_branch_vars} free={l1_cand.eff_free_nodes} pair={l1_cand.meta['keep2']} "
        f"rebuilt={l1_chg}/538 wall={l1_res['wall_sec']}s (verify.py + ./src/verify PASS!)",
        flush=True,
    )

    # 2b. NEW L2_1BLOCK_UNION repair (ebv in [1240..1540]) using real elite 4k_ls partners!
    partners_538 = [(b.uid, b.arr0, b.conflicts[0], b.best_m) for b in elite[:3]]
    l2_res = l2_cand = None
    for att in range(1, 10):
        cand = make_l2_1block_union_candidate(
            arr_c1, "s6_538_c1_probe", cf_c1, 539, 0.70, partners_538, set(),
            random.Random(4300 + att), ebv_lo=1240, ebv_hi=1540, min_free_nodes=320,
            target_n=538, wave_label="L2_SELFTEST",
        )
        if cand is None:
            continue
        res = _tier1_worker(
            {
                "cid": cand.cid, "wave_group": "L2_1BLOCK_UNION", "wave": "L2_SELFTEST", "target_n": 538,
                "dom_masks": cand.dom_masks, "dom_hash": cand.dom_hash, "avg_dom": cand.avg_dom,
                "wildcards": cand.eff_free_nodes, "parents": cand.parents, "meta": cand.meta,
                "solver": "cadical", "timeout_sec": 15.0, "seed": 4300 + att,
            }
        )
        if res["status"] == "SAT" and res.get("coloring") is not None:
            l2_res, l2_cand = res, cand
            break
    assert l2_res is not None and l2_cand is not None, "L2_1BLOCK_UNION failed to repair c=1 -> c=0 on N=538!"
    with tempfile.TemporaryDirectory(prefix="f4l_vfy2_") as td:
        vf = Path(td) / "l2_538.txt"
        vf.write_text(" ".join(str(c) for c in l2_res["coloring"]) + "\n", encoding="utf-8")
        dv2 = double_verify(vf, expected_n=538, max_colors=6, count_all=True)
        assert dv2.get("ok"), f"L2 double verify failed: {dv2}"
    l2_chg = sum(1 for a, b in zip((arr_c1 + 1).tolist(), l2_res["coloring"]) if a != b)
    print(
        f"  OK L2_1BLOCK_UNION REPAIRED c=1 -> c=0 on N=538! conf={cf_c1[:3]} | N_fix_1B={l2_cand.n_fix} "
        f"ebv={l2_cand.eff_branch_vars} free={l2_cand.eff_free_nodes} k_narrow={l2_cand.meta['k_narrow']} "
        f"rebuilt={l2_chg}/538 wall={l2_res['wall_sec']}s (verify.py + ./src/verify PASS!)",
        flush=True,
    )

    print("[4L-SAT-SELFTEST] 3. Verifying L1/L2/L3 batch generation & exact 3:2:1 RR (18 pops -> 9:6:3)...", flush=True)
    q1, q2, q3 = generate_l_batch(core, set(), {}, seed=41299, n_l1=12, n_l2=9, n_l3=6)
    assert len(q1) >= 9 and len(q2) >= 6 and len(q3) >= 3, f"Batch too small: {len(q1)},{len(q2)},{len(q3)}"
    qs = {"L1_2BLOCK_ASYM": list(q1), "L2_1BLOCK_UNION": list(q2), "L3_CROSS_DEEP_ASYM": list(q3)}
    cnts = {"L1_2BLOCK_ASYM": 0, "L2_1BLOCK_UNION": 0, "L3_CROSS_DEEP_ASYM": 0}
    for i in range(18):
        g = RR_321_L[i % 6]
        cnts[qs[g].pop(0).wave_group] += 1
    assert cnts == {"L1_2BLOCK_ASYM": 9, "L2_1BLOCK_UNION": 6, "L3_CROSS_DEEP_ASYM": 3}, f"3:2:1 mismatch {cnts}"
    print(
        f"  OK 3:2:1 RR EXACT: {cnts} | L1(N_fix={q1[0].n_fix}, ebv={q1[0].eff_branch_vars}, pal={q1[0].meta['best_pal']}) | "
        f"L2(N_fix_1B={q2[0].n_fix}, ebv={q2[0].eff_branch_vars}, free={q2[0].eff_free_nodes}, k_narrow={q2[0].meta['k_narrow']}) | "
        f"L3(n_elite={q3[0].meta['n_elite']}, avg={q3[0].avg_dom})",
        flush=True,
    )
    print(f"PASS_4L_SAT_L1_L2_L3_538_C0 elapsed={time.monotonic()-t0:.2f}s", flush=True)
    return 0


# =============================================================================
# 5. Main Autonomous Loop (12c, 3:2:1 RR, Independent L1/L2 Tuners, Deep4K 40m Once @ T1 #36)
# =============================================================================

def main() -> int:
    ap = argparse.ArgumentParser(description="Front L-A: Elite Mirrorless 2B + 1B-Union + Deep-Asym Cross SAT (3:2:1 RR)")
    ap.add_argument("--cpus", type=int, default=12)
    ap.add_argument("--tier1-timeout", type=float, default=180.0)
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()

    if args.selftest:
        return run_selftest()

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    cpus = max(2, int(args.cpus))
    rng = random.Random(4122026)

    print("[FrontL-A] Initializing Phase 4L Elite Mirrorless LNS SAT (L1:L2:L3 = 3:2:1 RR, Deep4K 40m once @ T1 #36)...", flush=True)

    prev_t1 = read_jsonl(LA_T1_LOG)
    prev_t2 = read_jsonl(LA_T2_LOG)
    prev_d4k = read_jsonl(LA_DEEP4K_LOG)
    seen_dom_hashes: set[str] = {str(r["dom_hash"]) for r in prev_t1 if r.get("dom_hash")}
    t2_done_hashes: set[str] = {str(r["dom_hash"]) for r in prev_t2 if r.get("dom_hash")}
    d4k_done_hashes: set[str] = {str(r["dom_hash"]) for r in prev_d4k if r.get("dom_hash")}

    d4k_target = load_deep4k_target()
    if d4k_target is not None and d4k_target.dom_hash in d4k_done_hashes:
        d4k_target = None

    seen_539_paths: set[str] = set()
    orbits_539: set[str] = set()
    all_539, st539 = load_l_pool(seen_539_paths, orbits_539, live_mode=False)
    core_539 = select_core_l(all_539, max_core=320)
    pair_cursor: dict[str, int] = {}

    bands: dict[str, list[int]] = {
        "L1_2BLOCK_ASYM": [1220, 1480],
        "L2_1BLOCK_UNION": [1240, 1540],
    }
    tuner_limits: dict[str, tuple[tuple[int, int], tuple[int, int]]] = {
        "L1_2BLOCK_ASYM": ((1130, 1390), (1520, 1780)),
        "L2_1BLOCK_UNION": ((970, 1270), (1540, 1840)),
    }
    tuner_windows: dict[str, list[tuple[str, float]]] = {"L1_2BLOCK_ASYM": [], "L2_1BLOCK_UNION": []}
    tuner_history: list[dict[str, Any]] = read_jsonl(LA_TUNER_LOG)[-12:]
    for ev in tuner_history:
        w = ev.get("wave")
        if w in bands and isinstance(ev.get("new_band"), list) and len(ev["new_band"]) == 2:
            (min_lo, min_hi), (max_lo, max_hi) = tuner_limits[w]
            bands[w] = [
                max(min_lo, min(max_lo, int(ev["new_band"][0]))),
                max(min_hi, min(max_hi, int(ev["new_band"][1]))),
            ]

    batch_cycle = 1
    q1, q2, q3 = generate_l_batch(
        core_539, seen_dom_hashes, pair_cursor, seed=91001,
        l1_band=(bands["L1_2BLOCK_ASYM"][0], bands["L1_2BLOCK_ASYM"][1]),
        l2_band=(bands["L2_1BLOCK_UNION"][0], bands["L2_1BLOCK_UNION"][1]),
        n_l1=150, n_l2=100, n_l3=50,
    )
    queues: dict[str, list[LCandidate]] = {"L1_2BLOCK_ASYM": q1, "L2_1BLOCK_UNION": q2, "L3_CROSS_DEEP_ASYM": q3}
    surv_buckets: dict[str, list[LCandidate]] = {g: [] for g in WAVES_L}

    t1_counts = {"total": len(prev_t1), "UNSAT": 0, "TIMEOUT": 0, "SAT": 0}
    grp_counts: dict[str, dict[str, int]] = {
        g: {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0, "fast_unsat_30s": 0}
        for g in WAVES_L
    }
    for r in prev_t1:
        stv = str(r.get("status", ""))
        if stv in t1_counts:
            t1_counts[stv] += 1
        g = str(r.get("wave_group", "L1_2BLOCK_ASYM"))
        if g in grp_counts:
            grp_counts[g]["total"] += 1
            if stv in grp_counts[g]:
                grp_counts[g][stv] += 1
            if stv == "UNSAT" and float(r.get("wall_sec", 999)) < 30.0:
                grp_counts[g]["fast_unsat_30s"] += 1

    t2_results = list(prev_t2)
    d4k_results = list(prev_d4k)
    recent_t1: list[dict[str, Any]] = []
    live_ingested_4l_elite = 0
    live_ingested_4l_hi = 0
    task_seq = len(prev_t1)
    t1_rr_idx = 0
    t2_rr_idx = 0

    elite_cnt = sum(1 for b in core_539 if b.is_elite)
    print(
        f"[FrontL-A] READY! pool={st539} (core={len(core_539)}, elite={elite_cnt}) | "
        f"Bands: L1={bands['L1_2BLOCK_ASYM']} L2={bands['L2_1BLOCK_UNION']} | Deep4K_rem={1 if d4k_target else 0} | "
        f"Queues: L1={len(q1)} L2={len(q2)} L3={len(q3)}",
        flush=True,
    )

    summary_state: dict[str, Any] = {
        "active_stage": "LA_INIT",
        "batch_cycle": batch_cycle,
        "elite_core_count": elite_cnt,
        "auto_tuner_bands": {k: list(v) for k, v in bands.items()},
        "auto_tuner_history": tuner_history[-8:],
        "live_ingested_4l_elite": 0,
        "live_ingested_4l_hi": 0,
        "deep4k_pending": (d4k_target.cid if d4k_target else None),
        "deep4k_done": d4k_results,
        "queues_remaining": {g: len(queues[g]) for g in WAVES_L},
        "t1_counts": t1_counts,
        "grp_counts": grp_counts,
        "survivors_by_group": {g: 0 for g in WAVES_L},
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
        old_b = list(bands[wave_g])
        (min_lo, min_hi), (max_lo, max_hi) = tuner_limits[wave_g]
        action = "HOLD"
        if fast_unsat / 20.0 >= 0.85:
            new_lo = min(max_lo, old_b[0] + 100)
            new_hi = min(max_hi, old_b[1] + 100)
            if [new_lo, new_hi] != old_b:
                bands[wave_g] = [new_lo, new_hi]
                action = "WIDEN_+100"
        elif to_cnt / 20.0 >= 0.75:
            new_lo = max(min_lo, old_b[0] - 90)
            new_hi = max(min_hi, old_b[1] - 90)
            if [new_lo, new_hi] != old_b:
                bands[wave_g] = [new_lo, new_hi]
                action = "NARROW_-90"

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
        append_log(LA_TUNER_LOG, ev)
        tuner_history.append(ev)
        win.clear()
        print(
            f"[FrontL-A][AUTO-TUNER {wave_g}] fast_unsat={fast_unsat}/20 timeout={to_cnt}/20 -> {action} {old_b} -> {bands[wave_g]}",
            flush=True,
        )
        if action != "HOLD":
            lo_b, hi_b = bands[wave_g]
            queues[wave_g] = [c for c in queues[wave_g] if lo_b <= c.eff_branch_vars <= hi_b]
        summary_state["auto_tuner_bands"] = {k: list(v) for k, v in bands.items()}
        summary_state["auto_tuner_history"] = tuner_history[-8:]

    def refresh_live_4l() -> None:
        nonlocal live_ingested_4l_elite, live_ingested_4l_hi
        new_b, _ = load_l_pool(seen_539_paths, orbits_539, live_mode=True)
        if not new_b:
            return
        elite_pool = [b for b in core_539 if b.is_elite] or core_539

        elite_injected = 0
        for nb in new_b:
            all_539.insert(0, nb)
            core_539.insert(0, nb)
            if nb.is_elite:
                elite_pool.insert(0, nb)
                live_ingested_4l_elite += 1
            else:
                live_ingested_4l_hi += 1
            if len(core_539) > 360:
                core_539.pop()

            # Inject newest elite (pal < 0.85 or broken trap) straight to the FRONT of L1, L2, L3 (max 12 per tick to stay <0.5s)!
            if not nb.is_elite or elite_injected >= 12:
                continue
            elite_injected += 1
            wtag = "LIVE_ELITE"

            # L1: generate up to 10 systematic pair surgeries for this new star!
            l1_new: list[LCandidate] = []
            for _ in range(16):
                if len(l1_new) >= 10:
                    break
                c = make_l1_2block_asym_candidate(
                    nb.arr0, nb.uid, nb.conflicts[0], nb.best_m, nb.best_pal, seen_dom_hashes, rng,
                    pair_cursor=pair_cursor, ebv_lo=bands["L1_2BLOCK_ASYM"][0], ebv_hi=bands["L1_2BLOCK_ASYM"][1],
                    min_free_nodes=280, target_n=539, wave_label=f"L1_{wtag}",
                )
                if c is not None:
                    l1_new.append(c)
            if l1_new:
                l1_new.sort(key=lambda c: c.eff_branch_vars)
                queues["L1_2BLOCK_ASYM"] = (l1_new + queues["L1_2BLOCK_ASYM"])[:500]

            # L2: 1-Block freeze from nb + union with 2..3 other elite partners!
            l2_new: list[LCandidate] = []
            for _ in range(20):
                if len(l2_new) >= 8:
                    break
                partners = []
                uids = {nb.uid}
                ucn = set(nb.conf_nodes)
                for _ in range(20):
                    if len(partners) >= 2:
                        break
                    pb = _pick_weighted_elite(elite_pool, rng)
                    if pb.uid not in uids and not (pb.conf_nodes & ucn):
                        partners.append((pb.uid, pb.arr0, pb.conflicts[0], pb.best_m))
                        uids.add(pb.uid)
                        ucn |= pb.conf_nodes
                if len(partners) >= 2:
                    c = make_l2_1block_union_candidate(
                        nb.arr0, nb.uid, nb.conflicts[0], nb.best_m, nb.best_pal, partners, seen_dom_hashes, rng,
                        ebv_lo=bands["L2_1BLOCK_UNION"][0], ebv_hi=bands["L2_1BLOCK_UNION"][1],
                        min_free_nodes=320, target_n=539, wave_label=f"L2_{wtag}",
                    )
                    if c is not None:
                        l2_new.append(c)
            if l2_new:
                l2_new.sort(key=lambda c: c.eff_branch_vars)
                queues["L2_1BLOCK_UNION"] = (l2_new + queues["L2_1BLOCK_UNION"])[:500]

            # L3: deep-asymmetry cross union anchored at nb!
            l3_new: list[LCandidate] = []
            for _ in range(20):
                if len(l3_new) >= 4 or len(elite_pool) < 2:
                    break
                chosen = [nb]
                uids = {nb.uid}
                ucn = set(nb.conf_nodes)
                for _ in range(25):
                    if len(chosen) >= 4:
                        break
                    pb = _pick_weighted_elite(elite_pool, rng) if len(chosen) < 2 else rng.choice(core_539)
                    if pb.uid not in uids and not (pb.conf_nodes & ucn):
                        chosen.append(pb)
                        uids.add(pb.uid)
                        ucn |= pb.conf_nodes
                if len(chosen) >= 3:
                    c = make_l3_cross_deep_asym_candidate(chosen, seen_dom_hashes, rng, wave_label=f"L3_{wtag}")
                    if c is not None:
                        l3_new.append(c)
            if l3_new:
                l3_new.sort(key=lambda c: c.eff_branch_vars)
                queues["L3_CROSS_DEEP_ASYM"] = (l3_new + queues["L3_CROSS_DEEP_ASYM"])[:500]

            print(
                f"[FrontL-A][LIVE_ELITE] {nb.source} M={nb.best_m} pal={nb.best_pal:.4f} broken={nb.is_broken_trap} "
                f"conf={nb.conflicts[0][:3]} -> +L1={len(l1_new)} +L2={len(l2_new)} +L3={len(l3_new)}",
                flush=True,
            )
        summary_state["elite_core_count"] = sum(1 for b in core_539 if b.is_elite)

    last_empty_refill = 0.0

    def ensure_queues() -> None:
        nonlocal batch_cycle, last_empty_refill
        if any(len(queues[g]) == 0 for g in WAVES_L):
            now_m = time.monotonic()
            if not queues["L1_2BLOCK_ASYM"] and (now_m - last_empty_refill < 45.0):
                return
            batch_cycle += 1
            seed_v = 96000 + batch_cycle * 151 + rng.randint(1, 9999)
            n1, n2, n3 = generate_l_batch(
                core_539, seen_dom_hashes, pair_cursor, seed=seed_v,
                l1_band=(bands["L1_2BLOCK_ASYM"][0], bands["L1_2BLOCK_ASYM"][1]),
                l2_band=(bands["L2_1BLOCK_UNION"][0], bands["L2_1BLOCK_UNION"][1]),
                n_l1=(150 if not queues["L1_2BLOCK_ASYM"] else 0),
                n_l2=(100 if not queues["L2_1BLOCK_UNION"] else 0),
                n_l3=(50 if not queues["L3_CROSS_DEEP_ASYM"] else 0),
            )
            if not queues["L1_2BLOCK_ASYM"] and len(n1) < 15 and bands["L1_2BLOCK_ASYM"][1] < 1480:
                bands["L1_2BLOCK_ASYM"] = [min(1280, bands["L1_2BLOCK_ASYM"][0] + 60), min(1540, bands["L1_2BLOCK_ASYM"][1] + 60)]
                summary_state["auto_tuner_bands"] = {k: list(v) for k, v in bands.items()}
                n1_more, _, _ = generate_l_batch(
                    core_539, seen_dom_hashes, pair_cursor, seed=seed_v + 17,
                    l1_band=(bands["L1_2BLOCK_ASYM"][0], bands["L1_2BLOCK_ASYM"][1]),
                    l2_band=(bands["L2_1BLOCK_UNION"][0], bands["L2_1BLOCK_UNION"][1]),
                    n_l1=150, n_l2=0, n_l3=0,
                )
                n1.extend(n1_more)
            if not queues["L1_2BLOCK_ASYM"] and len(n1) == 0:
                last_empty_refill = now_m
            queues["L1_2BLOCK_ASYM"].extend(n1)
            queues["L2_1BLOCK_UNION"].extend(n2)
            queues["L3_CROSS_DEEP_ASYM"].extend(n3)
            print(
                f"[FrontL-A][REFILL C{batch_cycle}] L1={len(queues['L1_2BLOCK_ASYM'])}({bands['L1_2BLOCK_ASYM']}) "
                f"L2={len(queues['L2_1BLOCK_UNION'])}({bands['L2_1BLOCK_UNION']}) L3={len(queues['L3_CROSS_DEEP_ASYM'])}",
                flush=True,
            )

    def pop_t1() -> LCandidate | None:
        nonlocal t1_rr_idx
        ensure_queues()
        for _ in range(6):
            g = RR_321_L[t1_rr_idx % 6]
            t1_rr_idx += 1
            if queues[g]:
                return queues[g].pop(0)
        for g in WAVES_L:
            if queues[g]:
                return queues[g].pop(0)
        return None

    def pop_t2(max_take: int = 2) -> list[LCandidate]:
        nonlocal t2_rr_idx
        picked: list[LCandidate] = []
        for g in WAVES_L:
            surv_buckets[g].sort(key=lambda c: c.eff_branch_vars)
        while len(picked) < max_take and any(surv_buckets.values()):
            found = False
            for _ in range(6):
                g = RR_321_L[t2_rr_idx % 6]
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
        if time.monotonic() - last_refresh >= 30.0:
            refresh_live_4l()
            last_refresh = time.monotonic()

        summary_state["active_stage"] = "LA_TIER1_12W_ASYM"
        summary_state["batch_cycle"] = batch_cycle
        update_live(summary_state)

        in_flight: dict[Any, LCandidate] = {}
        burst_done = 0
        trigger_t2 = False
        burst_cap = 36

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
                        "seed": 80000 + task_seq,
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
                        print(f"[FrontL-A][T1] ERROR {cand.cid}: {exc}", flush=True)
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
                        rec = check_and_record_candidate(col, k=6, source=f"front_la_t1_{cand.cid}", meta=res)
                        res["record"] = rec
                        append_log(LA_T1_LOG, res)
                        summary_state["active_stage"] = "RECORD_FOUND"
                        summary_state["t1_counts"] = t1_counts
                        update_live(summary_state)
                        print(f"[FrontL-A][T1] !!! DOUBLE-VERIFIED WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)
                        return 0

                    append_log(LA_T1_LOG, res)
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
                            f"[FrontL-A][SURV {cand.wave_group}] {cand.cid} ebv={cand.eff_branch_vars} free={cand.eff_free_nodes} "
                            f"n_fix={cand.n_fix} {res['solver']} survived {res['wall_sec']}s!",
                            flush=True,
                        )
                    elif t1_counts["total"] % 6 == 0 or res["wall_sec"] >= 30.0:
                        print(
                            f"[FrontL-A][T1 #{t1_counts['total']} {cand.wave_group}] {cand.cid} "
                            f"ebv={cand.eff_branch_vars} n_fix={cand.n_fix} {res['solver']} -> {st_v} ({res['wall_sec']}s)",
                            flush=True,
                        )

                    if time.monotonic() - last_refresh >= 30.0:
                        refresh_live_4l()
                        last_refresh = time.monotonic()

                    tot_survs = sum(len(surv_buckets[g]) for g in WAVES_L)
                    deep4k_due = bool(d4k_target is not None and t1_counts["total"] >= 36)
                    if deep4k_due or (burst_done >= 20 and tot_survs >= 2) or burst_done >= burst_cap:
                        trigger_t2 = True

                    summary_state.update(
                        {
                            "live_ingested_4l_elite": live_ingested_4l_elite,
                            "live_ingested_4l_hi": live_ingested_4l_hi,
                            "queues_remaining": {g: len(queues[g]) for g in WAVES_L},
                            "t1_counts": t1_counts,
                            "grp_counts": grp_counts,
                            "survivors_by_group": {g: len(surv_buckets[g]) for g in WAVES_L},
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
                                    "seed": 80000 + task_seq,
                                },
                            )
                            in_flight[nfut] = nxt

        # --- One-Time 40m Deepening of Phase 4K's First Mirrorless 28m Survivor (K1_LIVE_LS_fbbc3b17ac) ---
        if not world_record_found() and d4k_target is not None and t1_counts["total"] >= 36:
            dcand = d4k_target
            d4k_target = None
            d4k_done_hashes.add(dcand.dom_hash)
            t2_done_hashes.add(dcand.dom_hash)
            hit = run_painless_t2(dcand, cpus=cpus, mix="kcl", results_list=t2_results, summary_state=summary_state, is_deep_4k=True)
            d4k_results = read_jsonl(LA_DEEP4K_LOG)
            summary_state["deep4k_pending"] = None
            summary_state["deep4k_done"] = d4k_results
            summary_state["t2_done"] = len(t2_results)
            summary_state["t2_unsat"] = sum(1 for r in t2_results if r["status"] == "UNSAT")
            summary_state["t2_timeout"] = sum(1 for r in t2_results if r["status"] == "TIMEOUT")
            summary_state["t2_results"] = t2_results[-15:]
            update_live(summary_state)
            if hit:
                return 0

        # --- Tier-2 Balanced 3:2:1 PaInleSS on Top 2 Survivors (Lowest ebv First!) ---
        if not world_record_found():
            batch_survs = pop_t2(max_take=2)
            for idx, s in enumerate(batch_survs):
                t2_done_hashes.add(s.dom_hash)
                summary_state["survivors_by_group"] = {g: len(surv_buckets[g]) for g in WAVES_L}
                mix = "kc" if ((len(t2_results) + idx) % 2 == 0) else "kcl"
                hit = run_painless_t2(s, cpus=cpus, mix=mix, results_list=t2_results, summary_state=summary_state, is_deep_4k=False)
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
