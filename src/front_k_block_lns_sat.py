#!/usr/bin/env python3
"""Front K-A (12 Cores, Phase 4K): 2-Block / 3-Block Surgical LNS SAT + Mirrorless Cross-Axis F5 + Golden 4J 35m Deepening.

Architecture (2 : 2 : 1 Weighted Round-Robin in BOTH Tier 1 & Tier 2, J2 6-Color Scattered Pinning REMOVED, NO 426v rollover!):
  - Mandatory Pre-Propagation Gate (`propagate_fixed_domains`, < 1 ms) on 1-indexed dom_masks[1..N].
  - Independent Per-Wave Auto-Tuners (every 20 Tier-1 runs per wave):
      * K1_2BLOCK: initial [1180..1480] | >=85% <30s UNSAT -> +100 (max [1480..1780]) | >=75% 180s TO -> -90 (min [950..1250])
      * K2_3BLOCK: initial [ 850..1220] | >=85% <30s UNSAT -> +100 (max [1150..1520]) | >=75% 180s TO -> -90 (min [650..1020])
  - 3 Waves (K1 : K2 : K3 = 2 : 2 : 1):
      * K1_2BLOCK (40%): 2 clean color classes outside conflict color pinned on safe outer nodes (N_fix in [185..240],
        eff_branch_vars in K1 band [1180..1480], eff_free_nodes >= 280), prioritizing new mirrorless `4k_ls` basins first.
        + One-time 35m (2100s) 12c PaInleSS deepening of Top-3 Golden 4J survivors (`golden_4j_top3.json`), at most 1 per 40 T1 scans!
      * K2_3BLOCK (40% — FIRST TIME!): 2.5 / 3-Block Deep Surgical LNS: 3 clean color classes (C_f1, C_f2, C_f3) outside
        conflict color; NEVER pins [1..S] (S in [18..28]), conflict + 1-hop Schur neighbors, or center-twin band; pins
        100% of safe (C_f1 U C_f2) + binary-searched 20%..85% of safe C_f3 to hit eff_branch_vars in [850..1220] and
        eff_free_nodes >= 200 after `propagate_fixed_domains`!
      * K3_CROSS_ASYM (20%): >= 3 distinct basins (mandatory >= 1 mirrorless `4k_ls` once available + distinct-M stars),
        Hungarian aligned, avg_dom in [3.20..3.52], propagation-verified.
  - 2-Tier Solver:
      * Tier 1: 12x CaDiCaL/Kissat (180s) -> collects 180s survivors
      * Tier 2: 12c PaInleSS (`kc`/`kcl`, 2:2:1 RR, lowest eff_branch_vars first):
          ebv <= 1250 -> 22m (1320s) | 1250 < ebv <= 1450 -> 28m (1680s) | ebv > 1450 -> 24m (1440s).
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

LOG_DIR = PROJECT_ROOT / "logs" / "phase4k"
KA_T1_LOG = LOG_DIR / "front_k_a_t1.jsonl"
KA_T2_LOG = LOG_DIR / "front_k_a_t2.jsonl"
KA_GOLDEN_LOG = LOG_DIR / "front_k_a_golden4j.jsonl"
KA_TUNER_LOG = LOG_DIR / "auto_tuner.jsonl"
KA_LIVE = LOG_DIR / "front_k_a_live.json"
GOLDEN_4J_FILE = LOG_DIR / "golden_4j_top3.json"
EVENTS_4K = LOG_DIR / "c1_4k_events.jsonl"

RR_221_K = ("K1_2BLOCK", "K2_3BLOCK", "K1_2BLOCK", "K2_3BLOCK", "K3_CROSS_ASYM")
WAVES_K = ("K1_2BLOCK", "K2_3BLOCK", "K3_CROSS_ASYM")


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
    _atomic_write_json(KA_LIVE, state)


# =============================================================================
# 1. Basin Pool Loader (Prioritizing Mirrorless `4k_ls` > Gold `4k_sm` > 4j/4i/4h)
# =============================================================================

@dataclass
class KBasin:
    uid: str
    source: str
    n: int
    arr0: np.ndarray
    conflicts: list[tuple[int, int, int, int]]
    conf_nodes: set[int]
    best_m: int
    best_pal: float
    is_non2x: bool
    is_4k_ls: bool
    is_4k_sm: bool
    is_broken_trap: bool
    priority: int  # 0 = 4k_ls (mirrorless!), 1 = 4k_sm, 2 = 4j/4i/4h/stars/M>=581, 3 = non2x, 4 = legacy


@dataclass
class KCandidate:
    cid: str
    wave_group: str  # "K1_2BLOCK" | "K2_3BLOCK" | "K3_CROSS_ASYM"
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


def _load_4k_meta_map() -> dict[str, dict[str, Any]]:
    mp: dict[str, dict[str, Any]] = {}
    for ev in read_jsonl(EVENTS_4K):
        f = ev.get("file", "")
        if f:
            mp[Path(f).name] = ev
    return mp


def load_k_pool(
    seen_paths: set[str],
    orbits_seen: set[str],
    live_mode: bool = False,
) -> tuple[list[KBasin], dict[str, int]]:
    stats = {"scanned": 0, "valid_c1": 0, "zm_dedup_dropped": 0, "new_basins": 0, "skipped_race": 0}
    out: list[KBasin] = []
    meta_4k = _load_4k_meta_map()

    if live_mode:
        paths = sorted(
            list(CHECKPOINTS_DIR.glob("c1_n539_4k_ls_*.txt")) + list(CHECKPOINTS_DIR.glob("c1_n539_4k_sm_*.txt")),
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )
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
        is_4k_ls = "_4k_ls_" in p.name
        is_4k_sm = "_4k_sm_" in p.name
        ev4k = meta_4k.get(p.name, {})
        is_ct = bool(ev4k.get("is_center_twin", is_n2 and (confs[0][1] + confs[0][2] == best_m)))
        is_broken = bool(is_n2 and not is_ct)
        is_recent_star = ("_4j_" in p.name) or ("_4i_" in p.name) or ("_4h_" in p.name) or (p.stem in INTERIOR_STARS) or (best_m >= 581)

        if is_4k_ls:
            prio = 0
        elif is_4k_sm:
            prio = 1
        elif is_recent_star:
            prio = 2
        elif is_n2:
            prio = 3
        else:
            prio = 4

        out.append(
            KBasin(
                uid=p.stem,
                source=p.name,
                n=539,
                arr0=arr0,
                conflicts=confs,
                conf_nodes={confs[0][0], confs[0][1], confs[0][2]},
                best_m=best_m,
                best_pal=best_pal,
                is_non2x=is_n2,
                is_4k_ls=is_4k_ls,
                is_4k_sm=is_4k_sm,
                is_broken_trap=is_broken,
                priority=prio,
            )
        )
        stats["new_basins"] += 1

    out.sort(key=lambda b: (b.priority, -int(b.is_broken_trap), -int(b.is_non2x), b.best_pal if b.is_4k_ls else -b.best_pal))
    return out, stats


def select_core_k(basins: list[KBasin], max_core: int = 240) -> list[KBasin]:
    chosen: list[KBasin] = []
    used: set[str] = set()
    for b in basins:
        if b.priority <= 2 and b.uid not in used and len(chosen) < max_core - 30:
            chosen.append(b)
            used.add(b.uid)
    by_m: dict[int, list[KBasin]] = {}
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


def load_golden_4j_targets() -> list[KCandidate]:
    """Load exact reconstructed Top-3 Golden 4J 18m TIMEOUT survivors for one-time 35m deepening."""
    if not GOLDEN_4J_FILE.exists():
        return []
    try:
        rows = json.loads(GOLDEN_4J_FILE.read_text(encoding="utf-8"))
    except Exception:
        return []
    out: list[KCandidate] = []
    for r in rows:
        dom = [int(x) for x in r.get("dom_masks", [])]
        if len(dom) != 540:
            continue
        dh = domain_hash(dom, 539)
        if dh != r.get("dom_hash"):
            continue
        pr = propagate_fixed_domains(dom, target_n=539)
        if pr["trivial_unsat"]:
            continue
        out.append(
            KCandidate(
                cid=f"GOLDEN4J_{r['cid']}",
                wave_group="K1_2BLOCK",
                wave="K1_GOLDEN4J_35M",
                target_n=539,
                dom_masks=pr["dom"],
                dom_hash=dh,
                avg_dom=pr["avg_dom"],
                eff_branch_vars=pr["eff_branch_vars"],
                eff_free_nodes=pr["eff_free_nodes"],
                n_fix=int(r.get("n_fix", pr["eff_fixed_nodes"])),
                parents=list(r.get("parents", [])),
                meta={**dict(r.get("meta", {})), "orig_cid": r["cid"], "exact_hash": True, "golden_4j": True},
            )
        )
    return out


# =============================================================================
# 2. Wave Generators: K1_2BLOCK (40%), K2_3BLOCK (40%), K3_CROSS_ASYM (20%)
# =============================================================================

def make_k1_2block_candidate(
    arr0: np.ndarray,
    uid: str,
    conf: tuple[int, int, int, int],
    best_m: int,
    best_pal: float,
    seen_hashes: set[str],
    rng: random.Random,
    ebv_lo: int = 1180,
    ebv_hi: int = 1480,
    min_free_nodes: int = 280,
    target_n: int = 539,
    wave_label: str = "K1_2BLOCK",
) -> KCandidate | None:
    """2-Clean-Color-Block Surgical LNS tuned to exact phase transition [1180..1480] (N_fix in [185..240])."""
    conf_col = int(arr0[conf[0] - 1])
    s_back = rng.randint(20, 32)
    protected = _conflict_1hop_nodes(conf, best_m, target_n)
    protected.update(range(1, min(s_back + 1, target_n + 1)))
    mid = best_m // 2
    rad = 18 if best_pal >= 0.72 else 10
    protected.update(range(max(1, mid - rad), min(target_n, mid + rad) + 1))

    other_cols = sorted(
        [c for c in range(6) if c != conf_col],
        key=lambda c: -int(np.sum(arr0[:target_n] == c)),
    )
    r_pick = rng.random()
    if r_pick < 0.50:
        keep2 = {other_cols[0], other_cols[1]}
    elif r_pick < 0.85:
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

    ordered_pool: list[int] = []
    i_s = i_o = 0
    while i_s < len(safe_sym_k2) or i_o < len(safe_oth_k2):
        if i_s < len(safe_sym_k2) and (i_o >= len(safe_oth_k2) or rng.random() < 0.70):
            ordered_pool.append(safe_sym_k2[i_s])
            i_s += 1
        else:
            ordered_pool.append(safe_oth_k2[i_o])
            i_o += 1
    n_pure_2b = len(ordered_pool)
    ordered_pool.extend(safe_c3[:35])  # tiny fallback ONLY if 2 blocks alone are slightly short of ebv_hi

    if len(ordered_pool) < 120:
        return None

    def eval_nfix(nf: int) -> dict[str, Any]:
        dom = [0] + [FULL_MASK] * target_n
        for x in ordered_pool[:nf]:
            dom[x] = 1 << int(arr0[x - 1])
        return propagate_fixed_domains(dom, target_n=target_n)

    goal_ebv = rng.randint(ebv_lo + 20, max(ebv_lo + 20, ebv_hi - 20))
    lo, hi = min(150, len(ordered_pool)), min(len(ordered_pool), 245)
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
            nf = max(120, min(len(ordered_pool), lo + delta))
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
    return KCandidate(
        cid=f"{wave_label}_{dh[:10]}",
        wave_group="K1_2BLOCK",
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
            "keep2": sorted(keep2),
            "n_pure_2b": n_pure_2b,
            "n_c3_spill": max(0, nf - n_pure_2b),
            "protected_nodes": len(protected),
            "eff_fixed_nodes": pr["eff_fixed_nodes"],
        },
    )


def make_k2_3block_candidate(
    arr0: np.ndarray,
    uid: str,
    conf: tuple[int, int, int, int],
    best_m: int,
    best_pal: float,
    seen_hashes: set[str],
    rng: random.Random,
    ebv_lo: int = 850,
    ebv_hi: int = 1220,
    min_free_nodes: int = 200,
    target_n: int = 539,
    wave_label: str = "K2_3BLOCK",
) -> KCandidate | None:
    """FIRST-TIME 2.5 / 3-Block Deep Surgical LNS!
    Pins 100% of safe (C_f1 U C_f2) + binary-searched 20%..85% of safe C_f3 (3 clean color classes outside conflict
    color), leaving 3 FULL color classes (including conflict color!) + [1..S] (S in [18..28]) + conflict 1-hop +
    center-twin band 100% FREE -> hits exact tight phase transition eff_branch_vars in [850..1220], free >= 200!
    """
    conf_col = int(arr0[conf[0] - 1])
    s_back = rng.randint(18, 28)
    protected = _conflict_1hop_nodes(conf, best_m, target_n)
    protected.update(range(1, min(s_back + 1, target_n + 1)))
    mid = best_m // 2
    rad = 16 if best_pal >= 0.72 else 10
    protected.update(range(max(1, mid - rad), min(target_n, mid + rad) + 1))

    other_cols = sorted(
        [c for c in range(6) if c != conf_col],
        key=lambda c: -int(np.sum(arr0[:target_n] == c)),
    )

    # Try up to 3 triples of 3 clean colors (C_f1, C_f2, C_f3) to hit strict 100% safe(C1 U C2) + [20%..85%] safe(C3)!
    goal_ebv = rng.randint(ebv_lo + 20, max(ebv_lo + 20, ebv_hi - 20))
    for _ in range(3):
        triple = rng.sample(other_cols, 3)
        # Put two moderate/large classes in C1 U C2, and 3rd class in C3 for smooth binary search
        triple.sort(key=lambda c: -int(np.sum(arr0[:target_n] == c)))
        if rng.random() < 0.45:
            c1, c2, c3 = triple[1], triple[2], triple[0]
        else:
            c1, c2, c3 = triple[0], triple[1], triple[2]

        safe_12: list[int] = []
        safe_c3_sym: list[int] = []
        safe_c3_oth: list[int] = []
        for x in range(1, target_n + 1):
            if x in protected:
                continue
            cx = int(arr0[x - 1])
            if cx == c1 or cx == c2:
                safe_12.append(x)
            elif cx == c3:
                mx = best_m - x
                if 1 <= mx <= target_n and int(arr0[mx - 1]) == cx:
                    safe_c3_sym.append(x)
                else:
                    safe_c3_oth.append(x)

        rng.shuffle(safe_c3_sym)
        rng.shuffle(safe_c3_oth)
        safe_c3 = safe_c3_sym + safe_c3_oth
        if len(safe_12) < 90 or len(safe_c3) < 20:
            continue

        # Base domain with 100% of safe (C_f1 U C_f2) pinned!
        base_dom = [0] + [FULL_MASK] * target_n
        for x in safe_12:
            base_dom[x] = 1 << int(arr0[x - 1])

        def eval_k3(k3: int) -> dict[str, Any]:
            dom = list(base_dom)
            for x in safe_c3[:k3]:
                dom[x] = 1 << int(arr0[x - 1])
            return propagate_fixed_domains(dom, target_n=target_n)

        k3_min = max(1, int(round(0.20 * len(safe_c3))))
        k3_max = max(k3_min, int(round(0.85 * len(safe_c3))))
        lo, hi = k3_min, k3_max
        best_hit: tuple[int, dict[str, Any], int] | None = None

        for _ in range(9):
            if lo > hi:
                break
            mid_k3 = (lo + hi) // 2
            pr = eval_k3(mid_k3)
            if pr["trivial_unsat"]:
                hi = mid_k3 - 1
                continue
            ebv = pr["eff_branch_vars"]
            fn = pr["eff_free_nodes"]
            if ebv_lo <= ebv <= ebv_hi and fn >= min_free_nodes:
                err = abs(ebv - goal_ebv)
                if best_hit is None or err < best_hit[0]:
                    best_hit = (err, pr, mid_k3)
            if ebv > goal_ebv and fn >= min_free_nodes:
                lo = mid_k3 + 1
            else:
                hi = mid_k3 - 1

        if best_hit is None:
            for delta in (-12, -8, -4, 0, 4, 8, 12):
                k3 = max(k3_min, min(k3_max, lo + delta))
                pr = eval_k3(k3)
                if not pr["trivial_unsat"] and ebv_lo <= pr["eff_branch_vars"] <= ebv_hi and pr["eff_free_nodes"] >= min_free_nodes:
                    err = abs(pr["eff_branch_vars"] - goal_ebv)
                    if best_hit is None or err < best_hit[0]:
                        best_hit = (err, pr, k3)

        if best_hit is not None:
            _, pr, k3 = best_hit
            dom_prop = pr["dom"]
            dh = domain_hash(dom_prop, target_n)
            if dh in seen_hashes:
                continue
            seen_hashes.add(dh)
            n_fix = len(safe_12) + k3
            return KCandidate(
                cid=f"{wave_label}_{dh[:10]}",
                wave_group="K2_3BLOCK",
                wave=wave_label,
                target_n=target_n,
                dom_masks=dom_prop,
                dom_hash=dh,
                avg_dom=pr["avg_dom"],
                eff_branch_vars=pr["eff_branch_vars"],
                eff_free_nodes=pr["eff_free_nodes"],
                n_fix=n_fix,
                parents=[uid],
                meta={
                    "M": best_m,
                    "best_pal": round(best_pal, 4),
                    "conf": list(conf[:3]),
                    "s_back": s_back,
                    "c12": [c1, c2],
                    "c3": c3,
                    "n_safe_12": len(safe_12),
                    "k3": k3,
                    "c3_frac": round(k3 / max(1, len(safe_c3)), 3),
                    "protected_nodes": len(protected),
                    "eff_fixed_nodes": pr["eff_fixed_nodes"],
                },
            )
    return None


def make_k3_cross_asym_candidate(
    basins: list[KBasin],
    seen_hashes: set[str],
    rng: random.Random,
    require_4k_ls: bool = False,
    wave_label: str = "K3_CROSS_ASYM",
) -> KCandidate | None:
    """Mirrorless Cross-Axis Family F5: >= 3 distinct basins (>= 1 `4k_ls` once available + distinct-M stars), avg_dom in [3.20..3.52]."""
    if len(basins) < 3:
        return None
    if require_4k_ls and not any(b.is_4k_ls for b in basins):
        return None
    axes = [b.best_m for b in basins]
    if len(set(axes)) < 3 and not any(b.is_4k_ls for b in basins):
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

    hint = rng.uniform(3.22, 3.50)
    dom, avg, _ = build_bounds_safe_domains(
        aligned,
        target_n=539,
        conflict_nodes=cnodes,
        min_avg_dom=3.20,
        max_avg_dom=3.52,
        max_extra_wc=70,
        always_open_conflicts=True,
        target_avg_hint=hint,
    )
    if dom is None or not (3.20 <= avg <= 3.52):
        return None
    pr = propagate_fixed_domains(dom, target_n=539)
    if pr["trivial_unsat"]:
        return None
    dom_prop = pr["dom"]
    dh = domain_hash(dom_prop, 539)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return KCandidate(
        cid=f"{wave_label}_{dh[:10]}",
        wave_group="K3_CROSS_ASYM",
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
            "n_4k_ls": sum(1 for b in basins if b.is_4k_ls),
            "n_4k_sm": sum(1 for b in basins if b.is_4k_sm),
        },
    )


def generate_k_batch(
    core: list[KBasin],
    seen_hashes: set[str],
    seed: int,
    k1_band: tuple[int, int] = (1180, 1480),
    k2_band: tuple[int, int] = (850, 1220),
    n_k1: int = 120,
    n_k2: int = 120,
    n_k3: int = 60,
) -> tuple[list[KCandidate], list[KCandidate], list[KCandidate]]:
    rng = random.Random(seed)
    ls_basins = [b for b in core if b.is_4k_ls]
    fresh = [b for b in core if b.priority <= 2] or core
    stars = [b for b in core if b.priority <= 2 or b.best_m >= 581] or core

    # 1. K1_2BLOCK (40%)
    q1: list[KCandidate] = []
    tries = 0
    while len(q1) < n_k1 and tries < n_k1 * 10:
        tries += 1
        if ls_basins and rng.random() < 0.45:
            b = rng.choice(ls_basins)
        else:
            b = rng.choice(fresh if rng.random() < 0.80 else core)
        c = make_k1_2block_candidate(
            b.arr0, b.uid, b.conflicts[0], b.best_m, b.best_pal, seen_hashes, rng,
            ebv_lo=k1_band[0], ebv_hi=k1_band[1], min_free_nodes=280, target_n=539, wave_label="K1_2BLOCK",
        )
        if c is not None:
            q1.append(c)
    q1.sort(key=lambda c: c.eff_branch_vars)

    # 2. K2_3BLOCK (40%)
    q2: list[KCandidate] = []
    tries = 0
    while len(q2) < n_k2 and tries < n_k2 * 12:
        tries += 1
        if ls_basins and rng.random() < 0.45:
            b = rng.choice(ls_basins)
        else:
            b = rng.choice(fresh if rng.random() < 0.80 else core)
        c = make_k2_3block_candidate(
            b.arr0, b.uid, b.conflicts[0], b.best_m, b.best_pal, seen_hashes, rng,
            ebv_lo=k2_band[0], ebv_hi=k2_band[1], min_free_nodes=200, target_n=539, wave_label="K2_3BLOCK",
        )
        if c is not None:
            q2.append(c)
    q2.sort(key=lambda c: c.eff_branch_vars)

    # 3. K3_CROSS_ASYM (20%)
    q3: list[KCandidate] = []
    by_ax: dict[int, list[KBasin]] = {}
    for b in core:
        by_ax.setdefault(b.best_m, []).append(b)
    all_axes = sorted(by_ax.keys())
    has_ls = len(ls_basins) > 0
    tries = 0
    while len(q3) < n_k3 and tries < n_k3 * 30 and len(all_axes) >= 3:
        tries += 1
        anc = rng.choice(ls_basins) if has_ls else rng.choice(stars)
        k = rng.choice((3, 4, 4))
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
        if len(chosen) == k and (len(used_ax) >= 3 or has_ls):
            c = make_k3_cross_asym_candidate(chosen, seen_hashes, rng, require_4k_ls=has_ls, wave_label="K3_CROSS_ASYM")
            if c is not None:
                q3.append(c)
    q3.sort(key=lambda c: c.eff_branch_vars)

    return q1, q2, q3


# =============================================================================
# 3. PaInleSS 12c Tier-2 & Golden-4J 35m Runner
# =============================================================================

def t2_budget_sec(ebv: int, is_golden_4j: bool = False) -> float:
    if is_golden_4j:
        return 2100.0  # 35m one-time deepening for Top-3 Golden 4J survivors
    if ebv <= 1250:
        return 1320.0  # 22m
    if ebv <= 1450:
        return 1680.0  # 28m
    return 1440.0  # 24m


def run_painless_t2(
    cand: KCandidate,
    cpus: int,
    mix: str,
    results_list: list[dict[str, Any]],
    summary_state: dict[str, Any],
    is_golden_4j: bool = False,
) -> bool:
    if world_record_found():
        return True
    meta = build_f5_domain_cnf(cand.dom_masks, 539)
    if meta.get("trivial_unsat"):
        return False
    n_vars = int(meta["num_vars"])
    n_clauses = int(meta["num_clauses"])
    timeout_sec = t2_budget_sec(cand.eff_branch_vars, is_golden_4j=is_golden_4j)

    summary_state["active_stage"] = f"K_GOLDEN4J_{cand.cid}" if is_golden_4j else f"K_T2_{cand.cid}"
    summary_state["active_painless"] = {
        "cid": cand.cid,
        "wave_group": cand.wave_group,
        "wave": cand.wave,
        "is_golden_4j": is_golden_4j,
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
    tag = "GOLDEN4J_35M" if is_golden_4j else "T2"
    print(
        f"[FrontK-A][{tag}] START {cpus}c PaInleSS {cand.cid} grp={cand.wave_group} ebv={cand.eff_branch_vars} "
        f"free={cand.eff_free_nodes} n_fix={cand.n_fix} vars={n_vars} cls={n_clauses} mix={mix} t={timeout_sec/60:.0f}m",
        flush=True,
    )
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="f4k_pl_") as td:
        cnf_path = Path(td) / f"{cand.cid}.cnf"
        write_dimacs(cnf_path, n_vars, meta["clauses"])
        p_res = solve_cnf_painless(cnf_path, cpus=cpus, timeout_sec=timeout_sec, solver_mix=mix)
    wall = round(time.monotonic() - t0, 3)
    st = p_res["status"]

    rec_row: dict[str, Any] = {
        "cid": cand.cid,
        "wave_group": cand.wave_group,
        "wave": cand.wave,
        "is_golden_4j": is_golden_4j,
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
        rec = check_and_record_candidate(col, k=6, source=f"front_ka_{tag.lower()}_{cand.cid}", meta=rec_row)
        rec_row["record"] = rec
        if rec.get("record_found"):
            hit = True
            summary_state["active_stage"] = "RECORD_FOUND"
            print(f"[FrontK-A][{tag}] !!! DOUBLE-VERIFIED WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)

    append_log(KA_T2_LOG, rec_row)
    if is_golden_4j:
        append_log(KA_GOLDEN_LOG, rec_row)
    results_list.append(rec_row)
    summary_state["active_painless"] = None
    print(f"[FrontK-A][{tag}] DONE {cand.cid}: {st} wall={wall}s", flush=True)
    return hit


# =============================================================================
# 4. Selftest: BOTH K1_2BLOCK & K2_3BLOCK Repair c=1 -> c=0 on N=538!
# =============================================================================

def run_selftest() -> int:
    t0 = time.monotonic()

    print("[4K-SAT-SELFTEST] 1. Loading pool & verifying Golden 4J Top-3 exact_hash targets...", flush=True)
    seen_p: set[str] = set()
    orbits: set[str] = set()
    basins, _ = load_k_pool(seen_p, orbits, live_mode=False)
    core = select_core_k(basins, max_core=240)
    golden = load_golden_4j_targets()
    assert len(golden) == 3, f"Expected 3 exact Golden 4J targets, got {len(golden)}"
    for g in golden:
        assert g.meta.get("exact_hash") is True and g.eff_branch_vars in (1263, 1352, 1407)
    print(
        f"  OK Golden 4J Top-3 loaded (3/3 exact_hash=True): "
        + ", ".join(f"{g.cid}(ebv={g.eff_branch_vars}, N_fix={g.n_fix})" for g in golden),
        flush=True,
    )

    # Check K1 & K2 calibration directly on N=539 pool basins (ZERO percolation avalanche!)
    pool_b = next(b for b in core if b.conflicts[0][2] <= 538)
    p_k1 = make_k1_2block_candidate(
        pool_b.arr0, pool_b.uid, pool_b.conflicts[0], pool_b.best_m, pool_b.best_pal, set(),
        random.Random(4111), ebv_lo=1180, ebv_hi=1480, min_free_nodes=280, target_n=539, wave_label="K1_POOL",
    )
    p_k2 = make_k2_3block_candidate(
        pool_b.arr0, pool_b.uid, pool_b.conflicts[0], pool_b.best_m, pool_b.best_pal, set(),
        random.Random(4112), ebv_lo=850, ebv_hi=1220, min_free_nodes=200, target_n=539, wave_label="K2_POOL",
    )
    assert p_k1 is not None and 1180 <= p_k1.eff_branch_vars <= 1480 and p_k1.eff_free_nodes >= 280
    assert p_k2 is not None and 850 <= p_k2.eff_branch_vars <= 1220 and p_k2.eff_free_nodes >= 200
    print(
        f"  OK Pool N=539 Calibration ({pool_b.source}): "
        f"K1_2BLOCK(N_fix={p_k1.n_fix}, ebv={p_k1.eff_branch_vars}, free={p_k1.eff_free_nodes}) | "
        f"K2_3BLOCK(N_fix={p_k2.n_fix}, ebv={p_k2.eff_branch_vars}, free={p_k2.eff_free_nodes}, c3_frac={p_k2.meta['c3_frac']})",
        flush=True,
    )

    print("[4K-SAT-SELFTEST] 2. REAL c=1 -> c=0 Repair on N=538 via BOTH K1_2BLOCK and K2_3BLOCK...", flush=True)
    # Construct genuine c=1 coloring on N=538 (single conflict on 1..538)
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

    # 2a. K1_2BLOCK repair (ebv in [1180..1480])
    k1_res = k1_cand = None
    for att in range(1, 8):
        cand = make_k1_2block_candidate(
            arr_c1, "s6_538_c1_probe", cf_c1, 539, 1.0, set(),
            random.Random(4200 + att), ebv_lo=1180, ebv_hi=1480, min_free_nodes=280, target_n=538, wave_label="K1_SELFTEST",
        )
        if cand is None:
            continue
        res = _tier1_worker(
            {
                "cid": cand.cid, "wave_group": "K1_2BLOCK", "wave": "K1_SELFTEST", "target_n": 538,
                "dom_masks": cand.dom_masks, "dom_hash": cand.dom_hash, "avg_dom": cand.avg_dom,
                "wildcards": cand.eff_free_nodes, "parents": cand.parents, "meta": cand.meta,
                "solver": "cadical", "timeout_sec": 15.0, "seed": 4200 + att,
            }
        )
        if res["status"] == "SAT" and res.get("coloring") is not None:
            k1_res, k1_cand = res, cand
            break
    assert k1_res is not None and k1_cand is not None, "K1_2BLOCK failed to repair c=1 -> c=0 on N=538!"
    with tempfile.TemporaryDirectory(prefix="f4k_vfy1_") as td:
        vf = Path(td) / "k1_538.txt"
        vf.write_text(" ".join(str(c) for c in k1_res["coloring"]) + "\n", encoding="utf-8")
        dv1 = double_verify(vf, expected_n=538, max_colors=6, count_all=True)
        assert dv1.get("ok"), f"K1 double verify failed: {dv1}"
    k1_chg = sum(1 for a, b in zip((arr_c1 + 1).tolist(), k1_res["coloring"]) if a != b)
    print(
        f"  OK K1_2BLOCK REPAIRED c=1 -> c=0 on N=538! conf={cf_c1[:3]} | N_fix={k1_cand.n_fix} "
        f"ebv={k1_cand.eff_branch_vars} free={k1_cand.eff_free_nodes} rebuilt={k1_chg}/538 "
        f"wall={k1_res['wall_sec']}s (verify.py + ./src/verify PASS!)",
        flush=True,
    )

    # 2b. K2_3BLOCK repair (ebv in [850..1220])
    k2_res = k2_cand = None
    for att in range(1, 10):
        cand = make_k2_3block_candidate(
            arr_c1, "s6_538_c1_probe", cf_c1, 539, 1.0, set(),
            random.Random(4300 + att), ebv_lo=850, ebv_hi=1220, min_free_nodes=200, target_n=538, wave_label="K2_SELFTEST",
        )
        if cand is None:
            continue
        res = _tier1_worker(
            {
                "cid": cand.cid, "wave_group": "K2_3BLOCK", "wave": "K2_SELFTEST", "target_n": 538,
                "dom_masks": cand.dom_masks, "dom_hash": cand.dom_hash, "avg_dom": cand.avg_dom,
                "wildcards": cand.eff_free_nodes, "parents": cand.parents, "meta": cand.meta,
                "solver": "cadical", "timeout_sec": 15.0, "seed": 4300 + att,
            }
        )
        if res["status"] == "SAT" and res.get("coloring") is not None:
            k2_res, k2_cand = res, cand
            break
    assert k2_res is not None and k2_cand is not None, "K2_3BLOCK failed to repair c=1 -> c=0 on N=538!"
    with tempfile.TemporaryDirectory(prefix="f4k_vfy2_") as td:
        vf = Path(td) / "k2_538.txt"
        vf.write_text(" ".join(str(c) for c in k2_res["coloring"]) + "\n", encoding="utf-8")
        dv2 = double_verify(vf, expected_n=538, max_colors=6, count_all=True)
        assert dv2.get("ok"), f"K2 double verify failed: {dv2}"
    k2_chg = sum(1 for a, b in zip((arr_c1 + 1).tolist(), k2_res["coloring"]) if a != b)
    print(
        f"  OK K2_3BLOCK REPAIRED c=1 -> c=0 on N=538! conf={cf_c1[:3]} | N_fix={k2_cand.n_fix} "
        f"ebv={k2_cand.eff_branch_vars} free={k2_cand.eff_free_nodes} c3_frac={k2_cand.meta['c3_frac']} "
        f"rebuilt={k2_chg}/538 wall={k2_res['wall_sec']}s (verify.py + ./src/verify PASS!)",
        flush=True,
    )

    print("[4K-SAT-SELFTEST] 3. Verifying K1/K2/K3 batch generation & exact 2:2:1 RR (15 pops -> 6:6:3)...", flush=True)
    q1, q2, q3 = generate_k_batch(core, set(), seed=41199, n_k1=8, n_k2=8, n_k3=5)
    assert len(q1) >= 6 and len(q2) >= 6 and len(q3) >= 3, f"Batch sizes too small: {len(q1)},{len(q2)},{len(q3)}"
    qs = {"K1_2BLOCK": list(q1), "K2_3BLOCK": list(q2), "K3_CROSS_ASYM": list(q3)}
    cnts = {"K1_2BLOCK": 0, "K2_3BLOCK": 0, "K3_CROSS_ASYM": 0}
    for i in range(15):
        g = RR_221_K[i % 5]
        cnts[qs[g].pop(0).wave_group] += 1
    assert cnts == {"K1_2BLOCK": 6, "K2_3BLOCK": 6, "K3_CROSS_ASYM": 3}, f"2:2:1 mismatch {cnts}"
    print(
        f"  OK 2:2:1 RR EXACT: {cnts} | K1(N_fix={q1[0].n_fix}, ebv={q1[0].eff_branch_vars}) | "
        f"K2(N_fix={q2[0].n_fix}, ebv={q2[0].eff_branch_vars}, c3={q2[0].meta['c3_frac']}) | "
        f"K3(axes={q3[0].meta['axes']}, avg={q3[0].avg_dom})",
        flush=True,
    )
    print(f"PASS_4K_SAT_2B_3B_REPAIR_538_C0 elapsed={time.monotonic()-t0:.2f}s", flush=True)
    return 0


# =============================================================================
# 5. Main Autonomous Loop (12c, 2:2:1 RR, Independent K1/K2 Tuners, Golden 4J 1-per-40 T1)
# =============================================================================

def main() -> int:
    ap = argparse.ArgumentParser(description="Front K-A: 2-Block / 3-Block Surgical LNS SAT (2:2:1 RR)")
    ap.add_argument("--cpus", type=int, default=12)
    ap.add_argument("--tier1-timeout", type=float, default=180.0)
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()

    if args.selftest:
        return run_selftest()

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    cpus = max(2, int(args.cpus))
    rng = random.Random(4112026)

    print("[FrontK-A] Initializing Phase 4K 2-Block/3-Block Surgical LNS SAT (2:2:1 RR, Golden 4J 35m Deepening)...", flush=True)

    prev_t1 = read_jsonl(KA_T1_LOG)
    prev_t2 = read_jsonl(KA_T2_LOG)
    prev_golden = read_jsonl(KA_GOLDEN_LOG)
    seen_dom_hashes: set[str] = {str(r["dom_hash"]) for r in prev_t1 if r.get("dom_hash")}
    t2_done_hashes: set[str] = {str(r["dom_hash"]) for r in prev_t2 if r.get("dom_hash")}
    golden_done_hashes: set[str] = {str(r["dom_hash"]) for r in prev_golden if r.get("dom_hash")}

    golden_targets = [g for g in load_golden_4j_targets() if g.dom_hash not in golden_done_hashes]
    next_golden_at_t1 = ((len(prev_t1) // 40) + 1) * 40  # Strictly at most 1 Golden 4J 35m job per 40 T1 scans!

    seen_539_paths: set[str] = set()
    orbits_539: set[str] = set()
    all_539, st539 = load_k_pool(seen_539_paths, orbits_539, live_mode=False)
    core_539 = select_core_k(all_539, max_core=240)

    # Independent Auto-Tuner bands & bounds per wave
    bands: dict[str, list[int]] = {
        "K1_2BLOCK": [1180, 1480],
        "K2_3BLOCK": [850, 1220],
    }
    tuner_limits: dict[str, tuple[tuple[int, int], tuple[int, int]]] = {
        "K1_2BLOCK": ((950, 1250), (1480, 1780)),   # (min_band, max_band)
        "K2_3BLOCK": ((650, 1020), (1150, 1520)),
    }
    tuner_windows: dict[str, list[tuple[str, float]]] = {"K1_2BLOCK": [], "K2_3BLOCK": []}
    tuner_history: list[dict[str, Any]] = read_jsonl(KA_TUNER_LOG)[-12:]
    for ev in tuner_history:
        w = ev.get("wave")
        if w in bands and isinstance(ev.get("new_band"), list) and len(ev["new_band"]) == 2:
            bands[w] = [int(ev["new_band"][0]), int(ev["new_band"][1])]

    batch_cycle = 1
    q1, q2, q3 = generate_k_batch(
        core_539, seen_dom_hashes, seed=90001,
        k1_band=(bands["K1_2BLOCK"][0], bands["K1_2BLOCK"][1]),
        k2_band=(bands["K2_3BLOCK"][0], bands["K2_3BLOCK"][1]),
        n_k1=120, n_k2=120, n_k3=60,
    )
    queues: dict[str, list[KCandidate]] = {"K1_2BLOCK": q1, "K2_3BLOCK": q2, "K3_CROSS_ASYM": q3}
    surv_buckets: dict[str, list[KCandidate]] = {"K1_2BLOCK": [], "K2_3BLOCK": [], "K3_CROSS_ASYM": []}

    t1_counts = {"total": len(prev_t1), "UNSAT": 0, "TIMEOUT": 0, "SAT": 0}
    grp_counts: dict[str, dict[str, int]] = {
        g: {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0, "fast_unsat_30s": 0}
        for g in WAVES_K
    }
    for r in prev_t1:
        stv = str(r.get("status", ""))
        if stv in t1_counts:
            t1_counts[stv] += 1
        g = str(r.get("wave_group", "K1_2BLOCK"))
        if g in grp_counts:
            grp_counts[g]["total"] += 1
            if stv in grp_counts[g]:
                grp_counts[g][stv] += 1
            if stv == "UNSAT" and float(r.get("wall_sec", 999)) < 30.0:
                grp_counts[g]["fast_unsat_30s"] += 1

    t2_results = list(prev_t2)
    golden_results = list(prev_golden)
    recent_t1: list[dict[str, Any]] = []
    live_ingested_4k_ls = 0
    live_ingested_4k_sm = 0
    task_seq = len(prev_t1)
    t1_rr_idx = 0
    t2_rr_idx = 0

    print(
        f"[FrontK-A] READY! 539_pool={st539} (core={len(core_539)}, distinct_axes={len({b.best_m for b in core_539})}) | "
        f"Bands: K1={bands['K1_2BLOCK']} K2={bands['K2_3BLOCK']} | Golden4J_rem={len(golden_targets)} (next@{next_golden_at_t1} T1) | "
        f"Queues: K1={len(q1)} K2={len(q2)} K3={len(q3)}",
        flush=True,
    )

    summary_state: dict[str, Any] = {
        "active_stage": "KA_INIT",
        "batch_cycle": batch_cycle,
        "distinct_axes_core": len({b.best_m for b in core_539}),
        "auto_tuner_bands": {k: list(v) for k, v in bands.items()},
        "auto_tuner_history": tuner_history[-8:],
        "live_ingested_4k_ls": 0,
        "live_ingested_4k_sm": 0,
        "golden4j_remaining": [g.cid for g in golden_targets],
        "golden4j_done": golden_results,
        "next_golden_at_t1": next_golden_at_t1,
        "queues_remaining": {g: len(queues[g]) for g in WAVES_K},
        "t1_counts": t1_counts,
        "grp_counts": grp_counts,
        "survivors_by_group": {g: 0 for g in WAVES_K},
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
        (min_lo, min_hi), (max_lo, max_hi) = tuner_limits[wave_g]
        action = "HOLD"
        if fast_r >= 0.85:
            new_lo = min(max_lo, old_b[0] + 100)
            new_hi = min(max_hi, old_b[1] + 100)
            if [new_lo, new_hi] != old_b:
                bands[wave_g] = [new_lo, new_hi]
                action = "WIDEN_+100"
        elif to_r >= 0.75:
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
        append_log(KA_TUNER_LOG, ev)
        tuner_history.append(ev)
        win.clear()
        print(
            f"[FrontK-A][AUTO-TUNER {wave_g}] fast_unsat={fast_unsat}/20 timeout={to_cnt}/20 -> {action} {old_b} -> {bands[wave_g]}",
            flush=True,
        )
        if action != "HOLD":
            lo_b, hi_b = bands[wave_g]
            queues[wave_g] = [c for c in queues[wave_g] if lo_b <= c.eff_branch_vars <= hi_b]
        summary_state["auto_tuner_bands"] = {k: list(v) for k, v in bands.items()}
        summary_state["auto_tuner_history"] = tuner_history[-8:]

    def refresh_live_4k() -> None:
        nonlocal live_ingested_4k_ls, live_ingested_4k_sm
        new_b, _ = load_k_pool(seen_539_paths, orbits_539, live_mode=True)
        if not new_b:
            return
        by_ax: dict[int, list[KBasin]] = {}
        for b in core_539:
            by_ax.setdefault(b.best_m, []).append(b)

        for nb in new_b:
            all_539.insert(0, nb)
            core_539.insert(0, nb)
            by_ax.setdefault(nb.best_m, []).insert(0, nb)
            if len(core_539) > 280:
                core_539.pop()
            if nb.is_4k_ls:
                live_ingested_4k_ls += 1
            elif nb.is_4k_sm:
                live_ingested_4k_sm += 1

            wtag = "LIVE_LS" if nb.is_4k_ls else "LIVE_SM"

            # 1. Inject fresh K1_2BLOCK straight to front (prioritizing mirrorless 4k_ls!)
            k1_new: list[KCandidate] = []
            for _ in range(28):
                if len(k1_new) >= (12 if nb.is_4k_ls else 8):
                    break
                c = make_k1_2block_candidate(
                    nb.arr0, nb.uid, nb.conflicts[0], nb.best_m, nb.best_pal, seen_dom_hashes, rng,
                    ebv_lo=bands["K1_2BLOCK"][0], ebv_hi=bands["K1_2BLOCK"][1],
                    min_free_nodes=280, target_n=539, wave_label=f"K1_{wtag}",
                )
                if c is not None:
                    k1_new.append(c)
            if k1_new:
                k1_new.sort(key=lambda c: c.eff_branch_vars)
                queues["K1_2BLOCK"] = k1_new + queues["K1_2BLOCK"]

            # 2. Inject fresh K2_3BLOCK straight to front!
            k2_new: list[KCandidate] = []
            for _ in range(32):
                if len(k2_new) >= (12 if nb.is_4k_ls else 8):
                    break
                c = make_k2_3block_candidate(
                    nb.arr0, nb.uid, nb.conflicts[0], nb.best_m, nb.best_pal, seen_dom_hashes, rng,
                    ebv_lo=bands["K2_3BLOCK"][0], ebv_hi=bands["K2_3BLOCK"][1],
                    min_free_nodes=200, target_n=539, wave_label=f"K2_{wtag}",
                )
                if c is not None:
                    k2_new.append(c)
            if k2_new:
                k2_new.sort(key=lambda c: c.eff_branch_vars)
                queues["K2_3BLOCK"] = k2_new + queues["K2_3BLOCK"]

            # 3. Inject fresh K3_CROSS_ASYM!
            k3_new: list[KCandidate] = []
            all_axes = sorted(by_ax.keys())
            for _ in range(35):
                if len(k3_new) >= (6 if nb.is_4k_ls else 4) or len(all_axes) < 3:
                    break
                k = rng.choice((3, 4, 4))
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
                if len(chosen) == k and (len(used_ax) >= 3 or nb.is_4k_ls):
                    c = make_k3_cross_asym_candidate(chosen, seen_dom_hashes, rng, require_4k_ls=nb.is_4k_ls, wave_label=f"K3_{wtag}")
                    if c is not None:
                        k3_new.append(c)
            if k3_new:
                k3_new.sort(key=lambda c: c.eff_branch_vars)
                queues["K3_CROSS_ASYM"] = k3_new + queues["K3_CROSS_ASYM"]

            print(
                f"[FrontK-A][{wtag}] {nb.source} M={nb.best_m} pal={nb.best_pal:.4f} broken={nb.is_broken_trap} "
                f"conf={nb.conflicts[0][:3]} -> +K1={len(k1_new)} +K2={len(k2_new)} +K3={len(k3_new)}",
                flush=True,
            )
        summary_state["distinct_axes_core"] = len({b.best_m for b in core_539})

    def ensure_queues() -> None:
        nonlocal batch_cycle
        if any(len(queues[g]) == 0 for g in WAVES_K):
            batch_cycle += 1
            seed_v = 95000 + batch_cycle * 149 + rng.randint(1, 9999)
            n1, n2, n3 = generate_k_batch(
                core_539, seen_dom_hashes, seed=seed_v,
                k1_band=(bands["K1_2BLOCK"][0], bands["K1_2BLOCK"][1]),
                k2_band=(bands["K2_3BLOCK"][0], bands["K2_3BLOCK"][1]),
                n_k1=(120 if not queues["K1_2BLOCK"] else 0),
                n_k2=(120 if not queues["K2_3BLOCK"] else 0),
                n_k3=(60 if not queues["K3_CROSS_ASYM"] else 0),
            )
            queues["K1_2BLOCK"].extend(n1)
            queues["K2_3BLOCK"].extend(n2)
            queues["K3_CROSS_ASYM"].extend(n3)
            print(
                f"[FrontK-A][REFILL C{batch_cycle}] K1={len(queues['K1_2BLOCK'])}({bands['K1_2BLOCK']}) "
                f"K2={len(queues['K2_3BLOCK'])}({bands['K2_3BLOCK']}) K3={len(queues['K3_CROSS_ASYM'])}",
                flush=True,
            )

    def pop_t1() -> KCandidate | None:
        nonlocal t1_rr_idx
        ensure_queues()
        for _ in range(5):
            g = RR_221_K[t1_rr_idx % 5]
            t1_rr_idx += 1
            if queues[g]:
                return queues[g].pop(0)
        for g in WAVES_K:
            if queues[g]:
                return queues[g].pop(0)
        return None

    def pop_t2(max_take: int = 2) -> list[KCandidate]:
        nonlocal t2_rr_idx
        picked: list[KCandidate] = []
        for g in WAVES_K:
            surv_buckets[g].sort(key=lambda c: c.eff_branch_vars)
        while len(picked) < max_take and any(surv_buckets.values()):
            found = False
            for _ in range(5):
                g = RR_221_K[t2_rr_idx % 5]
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
        if time.monotonic() - last_refresh >= 35.0:
            refresh_live_4k()
            last_refresh = time.monotonic()

        summary_state["active_stage"] = "KA_TIER1_12W_2B3B"
        summary_state["batch_cycle"] = batch_cycle
        update_live(summary_state)

        in_flight: dict[Any, KCandidate] = {}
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
                        "seed": 70000 + task_seq,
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
                        print(f"[FrontK-A][T1] ERROR {cand.cid}: {exc}", flush=True)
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
                        rec = check_and_record_candidate(col, k=6, source=f"front_ka_t1_{cand.cid}", meta=res)
                        res["record"] = rec
                        append_log(KA_T1_LOG, res)
                        summary_state["active_stage"] = "RECORD_FOUND"
                        summary_state["t1_counts"] = t1_counts
                        update_live(summary_state)
                        print(f"[FrontK-A][T1] !!! DOUBLE-VERIFIED WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)
                        return 0

                    append_log(KA_T1_LOG, res)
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
                            f"[FrontK-A][SURV {cand.wave_group}] {cand.cid} ebv={cand.eff_branch_vars} free={cand.eff_free_nodes} "
                            f"n_fix={cand.n_fix} {res['solver']} survived {res['wall_sec']}s!",
                            flush=True,
                        )
                    elif t1_counts["total"] % 6 == 0 or res["wall_sec"] >= 30.0:
                        print(
                            f"[FrontK-A][T1 #{t1_counts['total']} {cand.wave_group}] {cand.cid} "
                            f"ebv={cand.eff_branch_vars} n_fix={cand.n_fix} {res['solver']} -> {st_v} ({res['wall_sec']}s)",
                            flush=True,
                        )

                    if time.monotonic() - last_refresh >= 35.0:
                        refresh_live_4k()
                        last_refresh = time.monotonic()

                    tot_survs = sum(len(surv_buckets[g]) for g in WAVES_K)
                    golden_due = bool(golden_targets and t1_counts["total"] >= next_golden_at_t1)
                    if golden_due or (burst_done >= 20 and tot_survs >= 2) or burst_done >= burst_cap:
                        trigger_t2 = True

                    summary_state.update(
                        {
                            "live_ingested_4k_ls": live_ingested_4k_ls,
                            "live_ingested_4k_sm": live_ingested_4k_sm,
                            "queues_remaining": {g: len(queues[g]) for g in WAVES_K},
                            "t1_counts": t1_counts,
                            "grp_counts": grp_counts,
                            "survivors_by_group": {g: len(surv_buckets[g]) for g in WAVES_K},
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
                                    "seed": 70000 + task_seq,
                                },
                            )
                            in_flight[nfut] = nxt

        # --- One-Time 35m Deepening of 1 Golden 4J Survivor (strictly at most 1 per 40 T1 scans!) ---
        if not world_record_found() and golden_targets and t1_counts["total"] >= next_golden_at_t1:
            g_cand = golden_targets.pop(0)
            golden_done_hashes.add(g_cand.dom_hash)
            t2_done_hashes.add(g_cand.dom_hash)
            next_golden_at_t1 = t1_counts["total"] + 40
            mix = "kcl" if (len(golden_results) % 2 == 0) else "kc"
            hit = run_painless_t2(g_cand, cpus=cpus, mix=mix, results_list=t2_results, summary_state=summary_state, is_golden_4j=True)
            golden_results = read_jsonl(KA_GOLDEN_LOG)
            summary_state["golden4j_remaining"] = [g.cid for g in golden_targets]
            summary_state["golden4j_done"] = golden_results
            summary_state["next_golden_at_t1"] = next_golden_at_t1
            summary_state["t2_done"] = len(t2_results)
            summary_state["t2_unsat"] = sum(1 for r in t2_results if r["status"] == "UNSAT")
            summary_state["t2_timeout"] = sum(1 for r in t2_results if r["status"] == "TIMEOUT")
            summary_state["t2_results"] = t2_results[-15:]
            update_live(summary_state)
            if hit:
                return 0

        # --- Tier-2 Balanced 2:2:1 PaInleSS on Top 2 Survivors (Lowest eff_branch_vars First!) ---
        if not world_record_found():
            batch_survs = pop_t2(max_take=2)
            for idx, s in enumerate(batch_survs):
                t2_done_hashes.add(s.dom_hash)
                summary_state["survivors_by_group"] = {g: len(surv_buckets[g]) for g in WAVES_K}
                mix = "kc" if ((len(t2_results) + idx) % 2 == 0) else "kcl"
                hit = run_painless_t2(s, cpus=cpus, mix=mix, results_list=t2_results, summary_state=summary_state, is_golden_4j=False)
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
