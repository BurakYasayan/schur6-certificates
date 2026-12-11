#!/usr/bin/env python3
"""Front H-A (12 Cores, Phase 4H): Top-4 Anomalous Overnight Survivors (Wave H1, 35m 12c PaInleSS)
Interleaved with Cross-Axis & Bounds-Safe Family F5 SAT (Wave H2, avg_dom in [3.10..3.52], NO 426v rollover!).

Architecture:
  - Wave H1 (Golden Top-4 Anomalous Overnight Survivors from logs/phase4g/front_g_night_tier2.jsonl):
      * Selects the 4 lowest-avg_dom TIMEOUT survivors ensuring >= 2 are G3 (N=538 extensions).
      * Reconstructs exact domains (verified against exact dom_hash & num_vars!) and solves on 12c PaInleSS (35m = 2100s).
      * Interleaved 1 H1 -> 1 full H2 burst -> 1 H1 -> ... so shifted-axis geometry is NEVER starved!
  - Wave H2 (avg_dom in [3.10..3.52], 2-Tier: 12x CaDiCaL/Kissat 180s -> 12c PaInleSS 18m/24m, 2:1:1 Round-Robin):
      * H2_CROSS (Priority 1, weight 2): Cross-axis unions of live shifted-axis c1_n539_4h_*.txt (M=539, M<539, M>542)
        with M=540..542 interior-triple stars & each other (ZERO modulo wraparound, all conflict nodes wildcarded!).
      * H2_ROT (Priority 2, weight 1): Strict bounds-safe unit-multiplier rotation ONLY on M in {539, 540, 541, 542, 543}.
        Whenever y = (m*x) % M has y == 0 or y > len(c), NEVER invents a random color or crashes — skips contribution
        from that copy (wildcard only if no copy covers x) and enforces avg_dom in [3.10..3.52]!
      * H2_538X (Priority 3, weight 1): Unions of M=539 4h live basins (or top semi-palindromic stars) with maximally
        diverse N=538 c=0 solutions, opening [530..539] + conflict nodes to all 6 colors.
  - Race-safe live checkpoint reader + infinite H2 refresh (NO 426v CnC rollover!).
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
from front_g_wide_f5_sat import (
    FULL_MASK,
    align_colors_exact,
    build_f5_domain_cnf,
    build_sweetspot_domains,
    decode_f5_model,
    domain_hash,
    get_units,
    load_538_c0_ancestors,
    max_first_color,
    rotate_unit,
    zm_orbit_signature,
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

LOG_DIR = PROJECT_ROOT / "logs" / "phase4h"
NIGHT_T2_LOG = PROJECT_ROOT / "logs" / "phase4g" / "front_g_night_tier2.jsonl"
HA_H1_LOG = LOG_DIR / "front_h_a_h1.jsonl"
HA_T1_LOG = LOG_DIR / "front_h_a_h2_tier1.jsonl"
HA_T2_LOG = LOG_DIR / "front_h_a_h2_tier2.jsonl"
HA_LIVE = LOG_DIR / "front_h_a_live.json"
EVOLVED_538_GZ = PROJECT_ROOT / "seeds" / "refs" / "Schur-Number-6" / "evolve538" / "evolved_words.txt.gz"

SKIP_COLOR = 6  # Sentinel meaning: out-of-bounds y==0 or y>len(c) -> contribute NO bit from this copy!

# Top interior-triple M=540..542 stars for H2-Cross synthesis with shifted-axis 4h basins!
INTERIOR_STARS = {
    "c1_n539_4g_bc6f79eb910c3d69",  # (149, 211, 360) pal=0.9740 M=540
    "c1_n539_4g_c1cf2a345da4d66c",  # (149, 242, 391) pal=0.9517 M=540
    "c1_n539_4f_f792c5012c42401d",  # (149, 211, 360) pal=0.9554 M=540
    "c1_n539_4f_fe82ec44ff61a623",  # (173, 194, 367) pal=0.9554 M=540
    "c1_n539_4g_0cf9dff4f552aa9a",  # (149, 242, 391) pal=0.9331 M=540
    "c1_n539_4g_f3968e5d2a61a42d",  # (31, 271, 302)  pal=0.6455 M=542
    "c1_n539_4g_04883787b3cd5644",  # (29, 271, 300)  pal=0.6418 M=542
}


def append_log(path: Path, entry: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(entry) + "\n")
        fh.flush()


def update_live(patch: dict[str, Any]) -> None:
    prev: dict[str, Any] = {}
    if HA_LIVE.exists():
        try:
            prev = json.loads(HA_LIVE.read_text(encoding="utf-8"))
        except Exception:
            prev = {}
    prev.update(patch)
    prev["updated_utc"] = _now_iso()
    _atomic_write_json(HA_LIVE, prev)


def h2_tier2_budget_sec(avg_dom: float) -> float:
    """3.10..3.32 -> 18 min (1080s); 3.32..3.52 -> 24 min (1440s)."""
    return 1080.0 if avg_dom <= 3.32 else 1440.0


def best_shifted_axis(arr0: np.ndarray) -> tuple[int, float]:
    """Find best palindrome axis across shifted range M in [528..554]."""
    n = len(arr0)
    best_m, best_r = 540, -1.0
    for m in range(528, 555):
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


# =============================================================================
# 1. Strict Bounds-Safe Unit Rotation (NEVER invents random colors, NEVER crashes!)
# =============================================================================

def rotate_unit_safe(arr0: np.ndarray, m: int, u: int, target_n: int) -> tuple[np.ndarray, int]:
    """Bounds-safe unit rotation c_u(x) = arr0[(u*x % m) - 1] strictly for m in {539, 540, 541, 542, 543}.

    Whenever y = (u * x) % m satisfies y == 0 or y > len(arr0), sets out[x-1] = SKIP_COLOR (6),
    which NEVER adds a bogus/random color and NEVER crashes! Returns (rot_arr0, skipped_count).
    """
    if m not in (539, 540, 541, 542, 543):
        raise ValueError(f"H2-Rot only permits M in {{539..543}}, got M={m}")
    n_src = len(arr0)
    out = np.full(target_n, SKIP_COLOR, dtype=np.uint8)
    skipped = 0
    for x in range(1, target_n + 1):
        y = (u * x) % m
        if 1 <= y <= n_src:
            c = int(arr0[y - 1])
            if 0 <= c < 6:
                out[x - 1] = c
            else:
                skipped += 1
        else:
            skipped += 1
    return out, skipped


def build_bounds_safe_domains(
    aligned_cols: list[np.ndarray],
    target_n: int,
    conflict_nodes: set[int] | None = None,
    forced_wildcards: set[int] | None = None,
    min_avg_dom: float = 3.10,
    max_avg_dom: float = 3.52,
    max_extra_wc: int = 56,
    always_open_conflicts: bool = True,
    target_avg_hint: float | None = None,
) -> tuple[list[int] | None, float, int]:
    """Bounds-safe domain union strictly in [min_avg_dom .. max_avg_dom].

    Unlike naive wildcarding, SKIP_COLOR (6) from an out-of-bounds rotated copy simply contributes
    NOTHING to dom[x] (no random color, no artificial inflation). Only if NO copy provides a valid color
    at x (dom[x] == 0) does x become FULL_MASK!
    """
    dom = [0] * (target_n + 1)
    for col in aligned_cols:
        clen = len(col)
        for x in range(1, target_n + 1):
            if x <= clen:
                c = int(col[x - 1])
                if 0 <= c < 6:
                    dom[x] |= 1 << c
                # SKIP_COLOR (6) -> contribute nothing from this copy!

    wc_count = 0
    # Any position uncovered by all copies becomes full 6-color wildcard
    for x in range(1, target_n + 1):
        if dom[x] == 0:
            dom[x] = FULL_MASK
            wc_count += 1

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
        for u in (1, 2, 3, 4, 5, 6, 180, 360, target_n, target_n - 1, target_n - 2, target_n - 3, target_n - 4):
            _add(u)
        for d in range(1, 28):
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
    return dom, avg, wc_count


# =============================================================================
# 2. Wave H1: Exact Reconstruction of Top-4 Anomalous Overnight Survivors
# =============================================================================

def _load_evolved_538_by_uid(uids: set[str]) -> dict[str, np.ndarray]:
    found: dict[str, np.ndarray] = {}
    for cname in ("s6_538.txt", "s6_538_b.txt", "s6_538_ev_nonpal.txt", "s6_538_ev_maxdist.txt", "s6_538_ev_q40.txt"):
        stem = Path(cname).stem
        if stem in uids:
            col, _ = load_coloring(PROJECT_ROOT / "seeds" / cname, max_colors=6, expected_n=538)
            found[stem] = np.asarray([c - 1 for c in col], dtype=np.uint8)
    if EVOLVED_538_GZ.exists() and len(found) < len(uids):
        with gzip.open(EVOLVED_538_GZ, "rt", encoding="utf-8") as fh:
            for line in fh:
                if not line or line.startswith("#"):
                    continue
                parts = line.split()
                if len(parts) >= 3 and parts[0] in uids and int(parts[1]) == 538:
                    found[parts[0]] = np.fromiter((ord(ch) - 48 for ch in parts[2]), dtype=np.uint8, count=538)
                    if len(found) == len(uids):
                        break
    return found


def select_and_reconstruct_h1_top4() -> list[dict[str, Any]]:
    """Select the 4 most anomalous (lowest avg_dom) TIMEOUT survivors from front_g_night_tier2.jsonl
    with >= 2 G3 (N=538 extension) candidates, and reconstruct their EXACT domains (verifying dom_hash!).
    """
    if not NIGHT_T2_LOG.exists():
        return []
    rows = [json.loads(l) for l in NIGHT_T2_LOG.read_text(encoding="utf-8").splitlines() if l.strip()]
    tos = [r for r in rows if r.get("status") == "TIMEOUT"]
    tos.sort(key=lambda r: (r["avg_dom"], r["num_vars"]))

    g3_tos = [r for r in tos if r.get("wave_group") == "G3"]
    other_tos = [r for r in tos if r.get("wave_group") != "G3"]

    # Pick lowest 2 non-G3 + lowest 2 G3 (guaranteeing >= 2 G3 and overall lowest avg_dom!)
    picked_raw = other_tos[:2] + g3_tos[:2]
    if len(picked_raw) < 4:
        for r in tos:
            if r not in picked_raw and len(picked_raw) < 4:
                picked_raw.append(r)
    picked_raw.sort(key=lambda r: r["avg_dom"])

    g3_uids: set[str] = set()
    for r in picked_raw:
        if r.get("wave_group") == "G3":
            g3_uids.update(r["parents"])
    ev_map = _load_evolved_538_by_uid(g3_uids)

    reconstructed: list[dict[str, Any]] = []
    for r in picked_raw:
        wg = r.get("wave_group", "G1")
        target_hash = r["dom_hash"]
        target_vars = int(r["num_vars"])
        target_avg = float(r["avg_dom"])
        dom_ok = None

        if wg == "G3":
            sols = [ev_map[u] for u in r["parents"]]
            units = r["meta"]["units_539"]
            ref = sols[0]
            aligned = [ref]
            for arr, u in zip(sols[1:], units[1:]):
                rot = arr if u == 1 else rotate_unit(arr, 539, u, 538)
                al, _ = align_colors_exact(ref, rot)
                aligned.append(al)
            wc_set = set(range(525, 540)) | set(range(262, 279)) | set(range(1, 7))
            # Sweep tiny hint neighborhood around target_avg to hit bit-exact dom_hash!
            for eps in (0.0, -0.0005, 0.0005, -0.002, 0.002, -0.005, 0.005):
                dom, avg, wc = build_sweetspot_domains(
                    aligned, target_n=539, forced_wildcards=wc_set,
                    min_avg_dom=3.10, max_avg_dom=3.48, max_extra_wc=48,
                    always_open_conflicts=False, target_avg_hint=target_avg + eps,
                )
                if dom is not None and domain_hash(dom, 539) == target_hash:
                    dom_ok = dom
                    break
            if dom_ok is None:
                dom_ok, _, _ = build_sweetspot_domains(
                    aligned, target_n=539, forced_wildcards=wc_set,
                    min_avg_dom=3.10, max_avg_dom=3.48, max_extra_wc=48,
                    always_open_conflicts=False, target_avg_hint=target_avg,
                )
        else:
            # G1 / G1_LIVE reconstruction from checkpoints/
            arrs = []
            conf_nodes: set[int] = set()
            for uid in r["parents"]:
                col, _ = load_coloring(CHECKPOINTS_DIR / f"{uid}.txt", max_colors=6, expected_n=539)
                for x, y, z, _ in find_schur_conflicts(col):
                    conf_nodes.update((x, y, z))
                arrs.append(np.asarray([c - 1 for c in col], dtype=np.uint8))
            ref = arrs[0]
            aligned = [ref]
            for arr in arrs[1:]:
                al, _ = align_colors_exact(ref, arr)
                aligned.append(al)
            for eps in (0.0, -0.0005, 0.0005, -0.002, 0.002, -0.005, 0.005):
                dom, avg, wc = build_sweetspot_domains(
                    aligned, target_n=539, conflict_nodes=conf_nodes,
                    min_avg_dom=3.10, max_avg_dom=3.48, max_extra_wc=56,
                    always_open_conflicts=True, target_avg_hint=target_avg + eps,
                )
                if dom is not None and domain_hash(dom, 539) == target_hash:
                    dom_ok = dom
                    break
            if dom_ok is None:
                dom_ok, _, _ = build_sweetspot_domains(
                    aligned, target_n=539, conflict_nodes=conf_nodes,
                    min_avg_dom=3.10, max_avg_dom=3.48, max_extra_wc=56,
                    always_open_conflicts=True, target_avg_hint=target_avg,
                )

        assert dom_ok is not None, f"Failed to reconstruct H1 target {r['cid']}"
        rec_hash = domain_hash(dom_ok, 539)
        rec_vars = sum(int(dom_ok[x]).bit_count() for x in range(1, 540))
        reconstructed.append({
            "cid": f"H1_{r['cid']}",
            "orig_cid": r["cid"],
            "wave_group": wg,
            "avg_dom": round(rec_vars / 539.0, 4),
            "num_vars": rec_vars,
            "exact_hash_match": (rec_hash == target_hash and rec_vars == target_vars),
            "dom_hash": rec_hash,
            "dom_masks": dom_ok,
            "parents": r["parents"],
            "meta": r["meta"],
        })
    return reconstructed


# =============================================================================
# 3. Race-Safe Pool Loader for Shifted-Axis 4h + 1108+ Basins
# =============================================================================

@dataclass
class ShiftedBasin:
    uid: str
    source: str
    n: int
    arr0: np.ndarray
    priority: int  # 0 = live 4h shifted-axis, 1 = interior stars, 2 = 4g/4f/4e, 3 = other
    best_m: int
    best_pal: float
    axis_bucket: str  # "M539", "LT539", "GT542", "MID540_542"
    max_q: int
    conflicts: list[tuple[int, int, int, int]] = field(default_factory=list)
    conf_nodes: set[int] = field(default_factory=set)
    is_non2x: bool = False


def _axis_bucket(m: int) -> str:
    if m == 539:
        return "M539"
    if m < 539:
        return "LT539"
    if m > 542:
        return "GT542"
    return "MID540_542"


def load_shifted_539_pool(
    seen_paths: set[str],
    existing_orbits: set[bytes],
    live_mode: bool = False,
) -> tuple[list[ShiftedBasin], dict[str, int]]:
    try:
        all_files = sorted(CHECKPOINTS_DIR.glob("c1_n539_*.txt"))
    except Exception:
        return [], {"scanned": 0, "new_ancestors": 0}

    def _prio(p: Path) -> tuple[int, float]:
        name, stem = p.name, p.stem
        try:
            mt = -p.stat().st_mtime
        except OSError:
            mt = 0.0
        if "_4h_" in name:
            return (0, mt)
        if stem in INTERIOR_STARS:
            return (1, mt)
        if "_4g_" in name:
            return (2, mt)
        if "_4f_" in name or "_4e_" in name:
            return (3, mt)
        return (4, mt)

    all_files.sort(key=_prio)
    stats = {"scanned": 0, "valid_c1": 0, "zm_dedup_dropped": 0, "new_ancestors": 0, "skipped_race": 0}
    out: list[ShiftedBasin] = []
    now_t = time.time()

    for p in all_files:
        sp = str(p)
        if sp in seen_paths:
            continue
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
            if not live_mode:
                seen_paths.add(sp)
            stats["skipped_race"] += 1
            continue

        seen_paths.add(sp)
        stats["scanned"] += 1
        confs = find_schur_conflicts(col)
        if len(confs) != 1:
            continue
        stats["valid_c1"] += 1
        arr0 = np.asarray([c - 1 for c in col], dtype=np.uint8)
        bm, bp = best_shifted_axis(arr0)
        # Dedup under Z_540^* & Z_best_m^* (if best_m in 539..543)
        sig_540 = zm_orbit_signature(arr0, 540)
        sig_bm = zm_orbit_signature(arr0, bm) if 539 <= bm <= 543 else hashlib.blake2b(arr0.tobytes(), digest_size=16).digest()
        if sig_540 in existing_orbits or sig_bm in existing_orbits:
            stats["zm_dedup_dropped"] += 1
            continue
        existing_orbits.add(sig_540)
        existing_orbits.add(sig_bm)

        x, y, z, _ = confs[0]
        name, stem = p.name, p.stem
        if "_4h_" in name:
            prio = 0
        elif stem in INTERIOR_STARS:
            prio = 1
        elif "_4g_" in name or "_4f_" in name or "_4e_" in name:
            prio = 2
        else:
            prio = 3

        out.append(
            ShiftedBasin(
                uid=stem, source=name, n=539, arr0=arr0, priority=prio,
                best_m=bm, best_pal=bp, axis_bucket=_axis_bucket(bm),
                max_q=max_first_color(arr0), conflicts=confs, conf_nodes={x, y, z}, is_non2x=(x != y),
            )
        )
        stats["new_ancestors"] += 1
    return out, stats


def select_core_shifted(all_539: list[ShiftedBasin], max_core: int = 140) -> list[ShiftedBasin]:
    # Keep ALL 4h shifted basins + ALL interior stars + diverse 4g/4f/4e + shifted-axis 4b!
    must = [b for b in all_539 if b.priority <= 1]
    sm_and_shifted = [b for b in all_539 if b.priority == 2 or b.axis_bucket != "MID540_542"]
    rest = [b for b in all_539 if b not in must and b not in sm_and_shifted]
    must.sort(key=lambda b: (b.priority, 0 if b.is_non2x else 1, -b.best_pal))
    sm_and_shifted.sort(key=lambda b: (0 if b.axis_bucket != "MID540_542" else 1, 0 if b.is_non2x else 1, -b.best_pal))

    selected = list(must)
    for b in sm_and_shifted:
        if len(selected) >= max_core - 24:
            break
        selected.append(b)
    rng = random.Random(4082026)
    rng.shuffle(rest)
    for b in rest:
        if len(selected) >= max_core:
            break
        selected.append(b)
    return selected


# =============================================================================
# 4. Wave H2 Candidate Generators (H2_CROSS, H2_ROT, H2_538X; avg_dom in [3.10..3.52])
# =============================================================================

@dataclass
class H2Candidate:
    cid: str
    wave_group: str  # "H2_CROSS", "H2_ROT", "H2_538X"
    wave: str
    target_n: int
    dom_masks: list[int]
    dom_hash: str
    avg_dom: float
    wildcards: int
    parents: list[str]
    meta: dict[str, Any]


def make_h2_cross_candidate(
    basins: list[ShiftedBasin],
    seen_hashes: set[str],
    rng: random.Random,
    wave_label: str = "H2_CROSS",
    min_avg: float = 3.10,
    max_avg: float = 3.52,
) -> H2Candidate | None:
    ref = basins[0]
    aligned = [ref.arr0]
    overlaps: list[float] = []
    conf_nodes = set(ref.conf_nodes)
    for b in basins[1:]:
        al, ov = align_colors_exact(ref.arr0, b.arr0)
        aligned.append(al)
        overlaps.append(round(ov, 4))
        conf_nodes.update(b.conf_nodes)

    hint = rng.uniform(min_avg + 0.02, max_avg - 0.02)
    dom, avg, wc = build_bounds_safe_domains(
        aligned, target_n=539, conflict_nodes=conf_nodes,
        min_avg_dom=min_avg, max_avg_dom=max_avg, max_extra_wc=56,
        always_open_conflicts=True, target_avg_hint=hint,
    )
    if dom is None:
        return None
    dh = domain_hash(dom, 539)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    axes = [b.best_m for b in basins]
    return H2Candidate(
        cid=f"{wave_label}_{dh[:10]}", wave_group="H2_CROSS", wave=wave_label,
        target_n=539, dom_masks=dom, dom_hash=dh, avg_dom=round(avg, 4), wildcards=wc,
        parents=[b.uid for b in basins],
        meta={
            "k_parents": len(basins), "axes": axes, "n_distinct_axes": len(set(axes)),
            "buckets": [b.axis_bucket for b in basins], "overlaps": overlaps,
            "confs": [b.conflicts[0][:3] for b in basins if b.conflicts],
            "non2x_cnt": sum(1 for b in basins if b.is_non2x),
            "h4_cnt": sum(1 for b in basins if b.priority == 0),
        },
    )


def make_h2_rot_candidates(
    parent: ShiftedBasin,
    target_n: int,
    seen_hashes: set[str],
    rng: random.Random,
    max_per_parent: int = 12,
    wave_label: str = "H2_ROT",
    min_avg: float = 3.10,
    max_avg: float = 3.52,
) -> list[H2Candidate]:
    """Strict bounds-safe rotation ONLY on M in {539, 540, 541, 542, 543}."""
    out: list[H2Candidate] = []
    base = np.full(target_n, SKIP_COLOR, dtype=np.uint8)
    base[: min(parent.n, target_n)] = parent.arr0[: min(parent.n, target_n)]

    moduli = [539, 540, 541, 542, 543]
    if parent.best_m in moduli:
        moduli.remove(parent.best_m)
        moduli.insert(0, parent.best_m)

    for m in moduli:
        if len(out) >= max_per_parent:
            break
        units = [u for u in get_units(m) if u != 1 and u != m - 1]
        rng.shuffle(units)
        good_rots: list[tuple[int, np.ndarray, float, int]] = []
        for u in units[:72]:
            rot, sk = rotate_unit_safe(parent.arr0, m, u, target_n)
            al, ov = align_colors_exact(base, rot)
            if 0.16 <= ov <= 0.72:
                good_rots.append((u, al, ov, sk))
            if len(good_rots) >= 18:
                break
        if len(good_rots) < 3:
            continue
        good_rots.sort(key=lambda t: abs(t[2] - 0.34))

        tries = 0
        while len(out) < max_per_parent and tries < 60:
            tries += 1
            k = rng.choice((4, 4, 5))
            if len(good_rots) < k - 1:
                continue
            picks = rng.sample(good_rots[: min(16, len(good_rots))], k - 1)
            cols = [base] + [p[1] for p in picks]
            hint = rng.uniform(min_avg + 0.02, max_avg - 0.02)
            dom, avg, wc = build_bounds_safe_domains(
                cols, target_n=target_n, conflict_nodes=parent.conf_nodes,
                min_avg_dom=min_avg, max_avg_dom=max_avg, max_extra_wc=56,
                always_open_conflicts=True, target_avg_hint=hint,
            )
            if dom is None:
                continue
            dh = domain_hash(dom, target_n)
            if dh in seen_hashes:
                continue
            seen_hashes.add(dh)
            out.append(
                H2Candidate(
                    cid=f"{wave_label}_M{m}_{dh[:10]}", wave_group="H2_ROT", wave=wave_label,
                    target_n=target_n, dom_masks=dom, dom_hash=dh, avg_dom=round(avg, 4), wildcards=wc,
                    parents=[parent.uid],
                    meta={"M": m, "k_rot": k, "units": [1] + [p[0] for p in picks], "skipped": [p[3] for p in picks]},
                )
            )
    return out


def make_h2_538x_candidate(
    anchor_539: ShiftedBasin,
    sols538: list[Any],
    seen_hashes: set[str],
    rng: random.Random,
    wave_label: str = "H2_538X",
    min_avg: float = 3.10,
    max_avg: float = 3.52,
) -> H2Candidate | None:
    """Combine M=539 4h (or star) basin with 3..4 diverse N=538 c=0 solutions, [530..539] + conflicts wildcarded!"""
    ref = anchor_539.arr0
    aligned = [ref]
    overlaps: list[float] = []
    units_539 = get_units(539)
    rot_used: list[int] = [1]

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
        aligned, target_n=539, conflict_nodes=anchor_539.conf_nodes, forced_wildcards=wc_set,
        min_avg_dom=min_avg, max_avg_dom=max_avg, max_extra_wc=48,
        always_open_conflicts=True, target_avg_hint=hint,
    )
    if dom is None:
        return None
    dh = domain_hash(dom, 539)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return H2Candidate(
        cid=f"{wave_label}_{dh[:10]}", wave_group="H2_538X", wave=wave_label,
        target_n=539, dom_masks=dom, dom_hash=dh, avg_dom=round(avg, 4), wildcards=wc,
        parents=[anchor_539.uid] + [b.uid for b in sols538],
        meta={"anchor_axis": anchor_539.best_m, "anchor_prio": anchor_539.priority, "units_539": rot_used, "overlaps": overlaps},
    )


def generate_h2_batch(
    core_539: list[ShiftedBasin],
    core_538: list[Any],
    seen_hashes: set[str],
    seed: int,
    n_cross: int = 160,
    n_rot: int = 80,
    n_538x: int = 80,
) -> tuple[list[H2Candidate], list[H2Candidate], list[H2Candidate]]:
    rng = random.Random(seed)
    h4_pool = [b for b in core_539 if b.priority == 0]
    star_pool = [b for b in core_539 if b.priority <= 1]
    shifted_pool = [b for b in core_539 if b.axis_bucket != "MID540_542"]
    m539_pool = [b for b in core_539 if b.axis_bucket == "M539"]

    # 1. H2_CROSS: prioritize cross-axis (distinct best_m!) combinations anchoring on 4h shifted + interior stars!
    q_cross: list[H2Candidate] = []
    anchors = h4_pool + shifted_pool + star_pool
    if not anchors:
        anchors = core_539
    tries = 0
    while len(q_cross) < n_cross and tries < n_cross * 28:
        tries += 1
        k = rng.choice((4, 4, 5))
        chosen = [rng.choice(anchors)]
        sub = 0
        while len(chosen) < k and sub < 40:
            sub += 1
            # Prefer a DIFFERENT axis than chosen[0] for genuine cross-axis defect cancellation!
            pool_pick = (star_pool if (len(chosen) == 1 and star_pool and rng.random() < 0.65) else core_539)
            cand_b = rng.choice(pool_pick)
            if any(cand_b.uid == u.uid or (cand_b.conf_nodes & u.conf_nodes) for u in chosen):
                continue
            if len(chosen) == 1 and cand_b.best_m == chosen[0].best_m and sub < 15:
                continue
            chosen.append(cand_b)
        if len(chosen) == k:
            c = make_h2_cross_candidate(chosen, seen_hashes, rng, wave_label="H2_CROSS")
            if c is not None:
                q_cross.append(c)
    q_cross.sort(key=lambda c: (round(c.avg_dom, 2), -c.meta.get("h4_cnt", 0), -c.meta.get("n_distinct_axes", 0)))

    # 2. H2_ROT: strict bounds-safe M in {539..543} rotations
    q_rot: list[H2Candidate] = []
    rot_parents = list(h4_pool) + [b for b in star_pool if b not in h4_pool] + [b for b in core_539 if b not in star_pool][:20]
    for p in rot_parents:
        if len(q_rot) >= n_rot:
            break
        q_rot.extend(make_h2_rot_candidates(p, 539, seen_hashes, rng, max_per_parent=10, wave_label="H2_ROT"))
    q_rot.sort(key=lambda c: c.avg_dom)

    # 3. H2_538X: M=539 4h basins (or interior stars) + 3..4 diverse N=538 c=0 solutions with [530..539] wildcarded!
    q_538x: list[H2Candidate] = []
    x_anchors = m539_pool + h4_pool + star_pool
    if not x_anchors:
        x_anchors = core_539[:24]
    if len(core_538) >= 4:
        tries = 0
        while len(q_538x) < n_538x and tries < n_538x * 24:
            tries += 1
            anc = rng.choice(x_anchors)
            k538 = rng.choice((3, 4))
            c = make_h2_538x_candidate(anc, rng.sample(core_538, k538), seen_hashes, rng, wave_label="H2_538X")
            if c is not None:
                q_538x.append(c)
    q_538x.sort(key=lambda c: c.avg_dom)

    return q_cross, q_rot, q_538x


# =============================================================================
# 5. Tier-1 Worker & Selftest (PASS_4H_SELFTEST_538_C0)
# =============================================================================

def _tier1_worker(task: dict[str, Any]) -> dict[str, Any]:
    dom_masks = task["dom_masks"]
    target_n = int(task["target_n"])
    solver = str(task["solver"])
    timeout_sec = float(task["timeout_sec"])
    seed = int(task["seed"])

    t0 = time.monotonic()
    meta = build_f5_domain_cnf(dom_masks, target_n)
    if meta.get("trivial_unsat"):
        return {
            "cid": task["cid"], "wave_group": task["wave_group"], "wave": task["wave"],
            "dom_hash": task["dom_hash"], "avg_dom": task["avg_dom"], "wildcards": task["wildcards"],
            "parents": task["parents"], "meta": task["meta"], "solver": solver,
            "status": "UNSAT", "trivial": True, "num_vars": 0, "num_clauses": 0, "conflicts": 0,
            "wall_sec": round(time.monotonic() - t0, 4), "coloring": None,
        }

    with tempfile.TemporaryDirectory(prefix="f4h_t1_") as td:
        cnf = Path(td) / "f4h.cnf"
        write_dimacs(cnf, meta["num_vars"], meta["clauses"])
        res = solve_cnf_file(cnf, solver=solver, timeout_sec=timeout_sec, seed=seed)

    coloring = decode_f5_model(res["true_vars"], meta["var_map"], target_n) if res["status"] == "SAT" else None
    return {
        "cid": task["cid"], "wave_group": task["wave_group"], "wave": task["wave"],
        "dom_hash": task["dom_hash"], "avg_dom": task["avg_dom"], "wildcards": task["wildcards"],
        "parents": task["parents"], "meta": task["meta"], "solver": solver,
        "status": res["status"], "trivial": False,
        "num_vars": meta["num_vars"], "num_clauses": meta["num_clauses"],
        "conflicts": res.get("conflicts"), "decisions": res.get("decisions"),
        "wall_sec": round(time.monotonic() - t0, 3), "coloring": coloring,
    }


def selftest() -> int:
    t0 = time.monotonic()
    print("[4H-SELFTEST] 1. Reconstructing Top-4 Anomalous H1 Overnight Survivors...", flush=True)
    h1_top4 = select_and_reconstruct_h1_top4()
    assert len(h1_top4) == 4, f"Expected 4 H1 targets, got {len(h1_top4)}"
    g3_cnt = sum(1 for h in h1_top4 if h["wave_group"] == "G3")
    assert g3_cnt >= 2, f"Expected >=2 G3 targets in H1, got {g3_cnt}"
    for h in h1_top4:
        print(f"  H1: {h['cid']} grp={h['wave_group']} avg={h['avg_dom']} vars={h['num_vars']} exact_hash={h['exact_hash_match']}", flush=True)
        assert h["exact_hash_match"], f"Exact hash mismatch on {h['cid']}!"

    print("[4H-SELFTEST] 2. Testing Bounds-Safe Rotation (y==0 & y>len(c) on M=543, len=538)...", flush=True)
    core_538, _ = load_538_c0_ancestors(max_diverse=24)
    rot543, sk543 = rotate_unit_safe(core_538[0].arr0, 543, 5, 538)
    assert sk543 >= 4 and int(np.sum(rot543 == SKIP_COLOR)) == sk543, f"Bounds-safe skip check failed: sk={sk543}"
    # Verify M outside {539..543} raises ValueError!
    try:
        rotate_unit_safe(core_538[0].arr0, 547, 5, 538)
        raise AssertionError("Should reject M=547!")
    except ValueError:
        pass
    print(f"  Bounds-safe OK: M=543 on len=538 skipped {sk543} out-of-range positions cleanly (0 random colors, 0 crash); M=547 blocked!", flush=True)

    print("[4H-SELFTEST] 3. Testing Cross-Union + Bounds-Safe Rotation SAT on N=538 (avg_dom in [3.10..3.52])...", flush=True)
    rng = random.Random(408)
    # Build a 5-copy cross-solution + bounds-safe M=543 rotation union on N=538!
    ref = core_538[0].arr0
    r1, _ = rotate_unit_safe(core_538[0].arr0, 543, 19, 538)  # hits y==0 and y>538!
    r2, _ = rotate_unit_safe(core_538[1].arr0, 539, 137, 538)
    a1, _ = align_colors_exact(ref, r1)
    a2, _ = align_colors_exact(ref, r2)
    a3, _ = align_colors_exact(ref, core_538[2].arr0)
    a4, _ = align_colors_exact(ref, core_538[3].arr0)
    dom538, avg538, wc538 = build_bounds_safe_domains([ref, a1, a2, a3, a4], 538, min_avg_dom=3.10, max_avg_dom=3.52, target_avg_hint=3.30)
    assert dom538 is not None and 3.10 <= avg538 <= 3.52, f"N=538 domain failed gate: avg={avg538}"
    res = _tier1_worker({
        "cid": "H2_TEST_538", "wave_group": "H2_CROSS", "wave": "H2_TEST", "target_n": 538,
        "dom_masks": dom538, "dom_hash": domain_hash(dom538, 538), "avg_dom": round(avg538, 4),
        "wildcards": wc538, "parents": ["s6_538"], "meta": {}, "solver": "cadical", "timeout_sec": 25.0, "seed": 42,
    })
    assert res["status"] == "SAT" and res["coloring"] is not None, f"N=538 SAT failed: {res['status']}"
    assert len(find_schur_conflicts(res["coloring"])) == 0
    with tempfile.TemporaryDirectory(prefix="f4h_vfy_") as td:
        vf = Path(td) / "test538_4h.txt"
        vf.write_text(" ".join(str(c) for c in res["coloring"]) + "\n", encoding="utf-8")
        vinfo = double_verify(vf, expected_n=538, max_colors=6, count_all=True)
        assert vinfo["ok"], f"Double verify failed: {vinfo}"
    print(
        f"  OK N=538 Cross+SafeRot SAT! avg_dom={avg538:.4f} vars={res['num_vars']} cls={res['num_clauses']} "
        f"wall={res['wall_sec']}s verify_c=0 (verify.py + ./src/verify PASS!)",
        flush=True,
    )
    print(f"PASS_4H_SELFTEST_538_C0 elapsed={time.monotonic()-t0:.2f}s", flush=True)
    return 0


# =============================================================================
# 6. Main Interleaved Loop (Wave H1 35m 12c PaInleSS <-> Wave H2 2-Tier F5)
# =============================================================================

def run_painless_job(
    cid: str,
    wave_group: str,
    wave: str,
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

    summary_state["active_stage"] = f"{stage_prefix}_{cid}"
    summary_state["active_painless"] = {
        "cid": cid, "wave_group": wave_group, "wave": wave, "avg_dom": avg_dom,
        "num_vars": meta["num_vars"], "num_clauses": meta["num_clauses"],
        "parents": parents, "cpus": cpus, "mix": mix,
        "timeout_sec": round(timeout_sec, 1), "started_utc": _now_iso(),
    }
    update_live(summary_state)
    print(
        f"[FrontH-A][{stage_prefix}] START 12c PaInleSS {cid} grp={wave_group} avg_dom={avg_dom} "
        f"vars={meta['num_vars']} cls={meta['num_clauses']} mix={mix} t={timeout_sec/60:.0f}m",
        flush=True,
    )
    with tempfile.TemporaryDirectory(prefix="f4h_pl_") as td:
        cnf = Path(td) / "f4h_pl.cnf"
        write_dimacs(cnf, meta["num_vars"], meta["clauses"])
        res = solve_cnf_painless(cnf, cpus=cpus, timeout_sec=timeout_sec, solver_mix=mix)

    entry = {
        "cid": cid, "wave_group": wave_group, "wave": wave, "dom_hash": dom_hash,
        "avg_dom": avg_dom, "parents": parents, "meta": meta_extra,
        "num_vars": meta["num_vars"], "num_clauses": meta["num_clauses"],
        "cpus": cpus, "mix": mix, "timeout_sec": round(timeout_sec, 1),
        "status": res["status"], "wall_sec": res["wall_sec"], "ts": time.time(),
    }
    if res["status"] == "SAT":
        col = decode_f5_model(res["true_vars"], meta["var_map"], 539)
        rec = check_and_record_candidate(col, k=6, source=f"front_ha_{stage_prefix}_{cid}", meta=entry)
        entry["record"] = rec
        append_log(log_path, entry)
        results_list.append(entry)
        summary_state["active_stage"] = "RECORD_FOUND"
        summary_state["active_painless"] = None
        update_live(summary_state)
        print(f"[FrontH-A][{stage_prefix}] !!! WORLD RECORD SAT HIT !!! {cid} rec={rec}", flush=True)
        return True

    print(f"[FrontH-A][{stage_prefix}] DONE {cid}: {res['status']} wall={res['wall_sec']}s", flush=True)
    append_log(log_path, entry)
    results_list.append(entry)
    summary_state["active_painless"] = None
    update_live(summary_state)
    return False


def main() -> int:
    ap = argparse.ArgumentParser(description="Front H-A (12c): H1 Top-4 Anomalous (35m) <-> H2 Cross-Axis F5 [3.10..3.52]")
    ap.add_argument("--cpus", type=int, default=12)
    ap.add_argument("--h1-timeout", type=float, default=2100.0, help="Wave H1 12c PaInleSS timeout (default 2100s=35m)")
    ap.add_argument("--tier1-timeout", type=float, default=180.0, help="Wave H2 Tier-1 timeout (default 180s)")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()

    if args.selftest:
        return selftest()

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    cpus = args.cpus

    # Resume prior 4H logs cleanly on watchdog restart
    h1_results: list[dict[str, Any]] = []
    h1_done_cids: set[str] = set()
    if HA_H1_LOG.exists():
        for line in HA_H1_LOG.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.strip():
                try:
                    r = json.loads(line)
                    h1_results.append(r)
                    h1_done_cids.add(r["cid"])
                except Exception:
                    pass

    seen_dom_hashes: set[str] = set()
    h2_t1_counts = {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0}
    h2_grp_counts = {g: {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0} for g in ("H2_CROSS", "H2_ROT", "H2_538X")}
    avg_min, avg_max = 99.0, 0.0
    if HA_T1_LOG.exists():
        for line in HA_T1_LOG.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.strip():
                try:
                    r = json.loads(line)
                    seen_dom_hashes.add(r["dom_hash"])
                    st = r["status"]
                    h2_t1_counts["total"] += 1
                    h2_t1_counts[st] = h2_t1_counts.get(st, 0) + 1
                    wg = r.get("wave_group", "H2_CROSS")
                    if wg in h2_grp_counts:
                        h2_grp_counts[wg]["total"] += 1
                        h2_grp_counts[wg][st] = h2_grp_counts[wg].get(st, 0) + 1
                    ad = float(r.get("avg_dom", 0.0))
                    if ad > 0:
                        avg_min, avg_max = min(avg_min, ad), max(avg_max, ad)
                except Exception:
                    pass

    h2_t2_results: list[dict[str, Any]] = []
    h2_t2_done_hashes: set[str] = set()
    if HA_T2_LOG.exists():
        for line in HA_T2_LOG.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.strip():
                try:
                    r = json.loads(line)
                    h2_t2_results.append(r)
                    h2_t2_done_hashes.add(r["dom_hash"])
                except Exception:
                    pass

    print("[FrontH-A] Reconstructing Top-4 Anomalous H1 targets & loading 1108+ shifted pools...", flush=True)
    h1_all = select_and_reconstruct_h1_top4()
    h1_queue = [h for h in h1_all if h["cid"] not in h1_done_cids]

    seen_539_paths: set[str] = set()
    orbits_539: set[bytes] = set()
    all_539, st539 = load_shifted_539_pool(seen_539_paths, orbits_539, live_mode=False)
    core_539 = select_core_shifted(all_539, max_core=140)
    core_538, st538 = load_538_c0_ancestors(max_diverse=84)

    rng = random.Random(int(time.time()) ^ 4082026)
    batch_cycle = 1
    qc, qr, qx = generate_h2_batch(core_539, core_538, seen_dom_hashes, seed=60001)
    queues: dict[str, list[H2Candidate]] = {"H2_CROSS": qc, "H2_ROT": qr, "H2_538X": qx}
    surv_buckets: dict[str, list[H2Candidate]] = {"H2_CROSS": [], "H2_ROT": [], "H2_538X": []}

    rr_pattern = ["H2_CROSS", "H2_CROSS", "H2_ROT", "H2_538X"]
    t1_rr_idx = 0
    t2_rr_idx = 0
    live_ingested_4h = 0
    task_seq = h2_t1_counts["total"]
    recent_t1: list[dict[str, Any]] = []

    print(
        f"[FrontH-A] READY! H1_remaining={len(h1_queue)}/4 ({[h['cid'] for h in h1_queue]}) | "
        f"539_pool={st539} (core={len(core_539)}) | H2 queues: CROSS={len(qc)} ROT={len(qr)} 538X={len(qx)}",
        flush=True,
    )

    summary_state: dict[str, Any] = {
        "active_stage": "HA_INIT",
        "h1_targets_total": len(h1_all),
        "h1_remaining": [h["cid"] for h in h1_queue],
        "h1_results": h1_results,
        "h2_batch_cycle": batch_cycle,
        "live_ingested_4h_basins": 0,
        "queues_remaining": {g: len(queues[g]) for g in ("H2_CROSS", "H2_ROT", "H2_538X")},
        "h2_t1_counts": h2_t1_counts,
        "h2_grp_counts": h2_grp_counts,
        "avg_dom_range": [round(avg_min, 4) if avg_min < 90 else None, round(avg_max, 4) if avg_max > 0 else None],
        "survivors_by_group": {"H2_CROSS": 0, "H2_ROT": 0, "H2_538X": 0},
        "h2_t2_done": len(h2_t2_results),
        "h2_t2_unsat": sum(1 for r in h2_t2_results if r["status"] == "UNSAT"),
        "h2_t2_timeout": sum(1 for r in h2_t2_results if r["status"] == "TIMEOUT"),
        "h2_t2_results": h2_t2_results[-15:],
        "active_painless": None,
        "recent_t1": [],
    }
    update_live(summary_state)

    def refresh_live_4h() -> None:
        nonlocal live_ingested_4h
        new_b, _ = load_shifted_539_pool(seen_539_paths, orbits_539, live_mode=True)
        if not new_b:
            return
        for nb in new_b:
            all_539.insert(0, nb)
            core_539.insert(0, nb)
            if len(core_539) > 180:
                core_539.pop()
            live_ingested_4h += 1

            # 1. Cross-axis live injections (front of H2_CROSS!)
            partners = [b for b in core_539[1:] if not (nb.conf_nodes & b.conf_nodes)]
            c_new: list[H2Candidate] = []
            for _ in range(60):
                if len(c_new) >= 12:
                    break
                k = rng.choice((4, 4, 5))
                chosen = [nb]
                for _t in range(30):
                    if len(chosen) >= k:
                        break
                    cb = rng.choice(partners[:50] if len(chosen) < 3 else partners)
                    if any(cb.uid == u.uid or (cb.conf_nodes & u.conf_nodes) for u in chosen):
                        continue
                    chosen.append(cb)
                if len(chosen) == k:
                    cand = make_h2_cross_candidate(chosen, seen_dom_hashes, rng, wave_label="H2_CROSS_LIVE")
                    if cand is not None:
                        c_new.append(cand)
            if c_new:
                c_new.sort(key=lambda c: c.avg_dom)
                queues["H2_CROSS"] = c_new + queues["H2_CROSS"]

            # 2. Bounds-safe rotation live injections (front of H2_ROT!)
            r_new = make_h2_rot_candidates(nb, 539, seen_dom_hashes, rng, max_per_parent=6, wave_label="H2_ROT_LIVE")
            if r_new:
                r_new.sort(key=lambda c: c.avg_dom)
                queues["H2_ROT"] = r_new + queues["H2_ROT"]

            # 3. If M=539 4h basin, inject H2_538X_LIVE straight to front of H2_538X!
            x_new: list[H2Candidate] = []
            if nb.axis_bucket == "M539" or nb.priority == 0:
                for _ in range(20):
                    if len(x_new) >= 6:
                        break
                    cand = make_h2_538x_candidate(nb, rng.sample(core_538, rng.choice((3, 4))), seen_dom_hashes, rng, wave_label="H2_538X_LIVE")
                    if cand is not None:
                        x_new.append(cand)
            if x_new:
                x_new.sort(key=lambda c: c.avg_dom)
                queues["H2_538X"] = x_new + queues["H2_538X"]

            print(
                f"[FrontH-A][LIVE_4H] {nb.source} M={nb.best_m}({nb.axis_bucket}) pal={nb.best_pal:.4f} "
                f"conf={nb.conflicts[0][:3]} -> +CROSS={len(c_new)} +ROT={len(r_new)} +538X={len(x_new)}",
                flush=True,
            )

    def ensure_h2_queues() -> None:
        nonlocal batch_cycle
        if any(len(queues[g]) == 0 for g in ("H2_CROSS", "H2_ROT", "H2_538X")):
            batch_cycle += 1
            seed_v = 60000 + batch_cycle * 137 + rng.randint(1, 9999)
            nc, nr, nx = generate_h2_batch(
                core_539, core_538, seen_dom_hashes, seed=seed_v,
                n_cross=(160 if not queues["H2_CROSS"] else 0),
                n_rot=(80 if not queues["H2_ROT"] else 0),
                n_538x=(80 if not queues["H2_538X"] else 0),
            )
            queues["H2_CROSS"].extend(nc)
            queues["H2_ROT"].extend(nr)
            queues["H2_538X"].extend(nx)
            print(
                f"[FrontH-A][H2_REFILL C{batch_cycle}] CROSS={len(queues['H2_CROSS'])} ROT={len(queues['H2_ROT'])} 538X={len(queues['H2_538X'])}",
                flush=True,
            )

    def pop_h2_t1() -> H2Candidate | None:
        nonlocal t1_rr_idx
        ensure_h2_queues()
        for _ in range(4):
            g = rr_pattern[t1_rr_idx % 4]
            t1_rr_idx += 1
            if queues[g]:
                return queues[g].pop(0)
        for g in ("H2_CROSS", "H2_ROT", "H2_538X"):
            if queues[g]:
                return queues[g].pop(0)
        return None

    def pop_h2_t2(max_take: int = 2) -> list[H2Candidate]:
        nonlocal t2_rr_idx
        picked: list[H2Candidate] = []
        for g in ("H2_CROSS", "H2_ROT", "H2_538X"):
            surv_buckets[g].sort(key=lambda c: (c.avg_dom, -c.meta.get("h4_cnt", 0)))
        while len(picked) < max_take and any(surv_buckets.values()):
            found = False
            for _ in range(4):
                g = rr_pattern[t2_rr_idx % 4]
                t2_rr_idx += 1
                if surv_buckets[g]:
                    picked.append(surv_buckets[g].pop(0))
                    found = True
                    break
            if not found:
                break
        return picked

    # === MAIN INTERLEAVED LOOP: 1 H2 burst FIRST (so T+20m has rich H2 + H1 data!), then 1 H1 -> 1 H2 -> ... ===
    # Actually let's start with 1 quick H2 burst (~3-5 min) -> then H1 #1 (35m) -> H2 burst -> H1 #2 -> ...
    # so by T+20 min we have BOTH live H2 Tier-1/Tier-2 results AND H1 #1 actively running (or done)!
    last_refresh = time.monotonic()
    h1_turn_next = False  # First run 1 fast H2 sweep burst (~4 min), THEN H1 #1 (35m), then alternate 1 H2 <-> 1 H1!

    while not world_record_found():
        if time.monotonic() - last_refresh >= 40.0:
            refresh_live_4h()
            last_refresh = time.monotonic()

        # --- WAVE H1 TURN (1 anomalous target at a time, 35m 12c PaInleSS) ---
        if h1_turn_next and h1_queue:
            h1_job = h1_queue.pop(0)
            mix = "kc" if (len(h1_results) % 2 == 0) else "kcl"
            summary_state["h1_remaining"] = [h["cid"] for h in h1_queue]
            hit = run_painless_job(
                cid=h1_job["cid"], wave_group=h1_job["wave_group"], wave="H1_ANOMALOUS",
                dom_masks=h1_job["dom_masks"], dom_hash=h1_job["dom_hash"], avg_dom=h1_job["avg_dom"],
                parents=h1_job["parents"], meta_extra=h1_job["meta"], cpus=cpus,
                timeout_sec=args.h1_timeout, mix=mix, log_path=HA_H1_LOG,
                results_list=h1_results, summary_state=summary_state, stage_prefix="H1_ANOM",
            )
            summary_state["h1_results"] = h1_results
            update_live(summary_state)
            if hit:
                return 0
            h1_turn_next = False
            continue

        # --- WAVE H2 TURN (Balanced 12w Tier-1 sweep burst -> Tier-2 PaInleSS on top 2 survivors) ---
        summary_state["active_stage"] = "HA_H2_TIER1_12W_SWEEP"
        summary_state["h2_batch_cycle"] = batch_cycle
        update_live(summary_state)

        in_flight: dict[Any, H2Candidate] = {}
        burst_done = 0
        trigger_t2 = False
        burst_cap = 24 if h1_queue else 36  # Keep bursts brisk while H1 targets still await!

        with ProcessPoolExecutor(max_workers=cpus) as pool:
            while len(in_flight) < cpus:
                cand = pop_h2_t1()
                if cand is None:
                    break
                task_seq += 1
                solver = "cadical" if (task_seq % 2 == 1) else "kissat"
                fut = pool.submit(
                    _tier1_worker,
                    {
                        "cid": cand.cid, "wave_group": cand.wave_group, "wave": cand.wave,
                        "target_n": cand.target_n, "dom_masks": cand.dom_masks, "dom_hash": cand.dom_hash,
                        "avg_dom": cand.avg_dom, "wildcards": cand.wildcards,
                        "parents": cand.parents, "meta": cand.meta,
                        "solver": solver, "timeout_sec": args.tier1_timeout, "seed": 40000 + task_seq,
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
                        print(f"[FrontH-A][H2-T1] ERROR {cand.cid}: {exc}", flush=True)
                        continue

                    col = res.pop("coloring", None)
                    res["ts"] = time.time()
                    st = res["status"]

                    h2_t1_counts["total"] += 1
                    h2_t1_counts[st] = h2_t1_counts.get(st, 0) + 1
                    gc = h2_grp_counts[cand.wave_group]
                    gc["total"] += 1
                    gc[st] = gc.get(st, 0) + 1
                    avg_min, avg_max = min(avg_min, cand.avg_dom), max(avg_max, cand.avg_dom)
                    burst_done += 1

                    if st == "SAT" and col is not None:
                        rec = check_and_record_candidate(col, k=6, source=f"front_ha_h2_t1_{cand.cid}", meta=res)
                        res["record"] = rec
                        append_log(HA_T1_LOG, res)
                        summary_state["active_stage"] = "RECORD_FOUND"
                        summary_state["h2_t1_counts"] = h2_t1_counts
                        update_live(summary_state)
                        print(f"[FrontH-A][H2-T1] !!! WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)
                        return 0

                    append_log(HA_T1_LOG, res)
                    recent_t1.append({
                        "cid": cand.cid, "grp": cand.wave_group, "wave": cand.wave,
                        "avg_dom": cand.avg_dom, "vars": res["num_vars"], "cls": res["num_clauses"],
                        "solver": res["solver"], "status": st, "wall_sec": res["wall_sec"],
                    })
                    recent_t1 = recent_t1[-25:]

                    if st == "TIMEOUT" and cand.dom_hash not in h2_t2_done_hashes:
                        surv_buckets[cand.wave_group].append(cand)
                        print(
                            f"[FrontH-A][H2-SURV {cand.wave_group}] {cand.cid} avg={cand.avg_dom} "
                            f"{res['num_vars']}v {res['solver']} survived {res['wall_sec']}s!",
                            flush=True,
                        )
                    elif h2_t1_counts["total"] % 6 == 0 or res["wall_sec"] >= 30.0:
                        print(
                            f"[FrontH-A][H2-T1 #{h2_t1_counts['total']} {cand.wave_group}] {cand.cid} "
                            f"avg={cand.avg_dom} {res['solver']} -> {st} ({res['wall_sec']}s)",
                            flush=True,
                        )

                    if time.monotonic() - last_refresh >= 40.0:
                        refresh_live_4h()
                        last_refresh = time.monotonic()

                    tot_survs = sum(len(surv_buckets[g]) for g in ("H2_CROSS", "H2_ROT", "H2_538X"))
                    if (burst_done >= 12 and tot_survs >= 2) or burst_done >= burst_cap:
                        trigger_t2 = True

                    summary_state.update({
                        "live_ingested_4h_basins": live_ingested_4h,
                        "queues_remaining": {g: len(queues[g]) for g in ("H2_CROSS", "H2_ROT", "H2_538X")},
                        "h2_t1_counts": h2_t1_counts,
                        "h2_grp_counts": h2_grp_counts,
                        "avg_dom_range": [round(avg_min, 4), round(avg_max, 4)],
                        "survivors_by_group": {g: len(surv_buckets[g]) for g in ("H2_CROSS", "H2_ROT", "H2_538X")},
                        "recent_t1": recent_t1[-12:],
                    })
                    update_live(summary_state)

                    if not trigger_t2 and not world_record_found():
                        nxt = pop_h2_t1()
                        if nxt is not None:
                            task_seq += 1
                            solver = "cadical" if (task_seq % 2 == 1) else "kissat"
                            nfut = pool.submit(
                                _tier1_worker,
                                {
                                    "cid": nxt.cid, "wave_group": nxt.wave_group, "wave": nxt.wave,
                                    "target_n": nxt.target_n, "dom_masks": nxt.dom_masks, "dom_hash": nxt.dom_hash,
                                    "avg_dom": nxt.avg_dom, "wildcards": nxt.wildcards,
                                    "parents": nxt.parents, "meta": nxt.meta,
                                    "solver": solver, "timeout_sec": args.tier1_timeout, "seed": 40000 + task_seq,
                                },
                            )
                            in_flight[nfut] = nxt

        # Run 1-2 H2 Tier-2 PaInleSS survivors (1 if H1 still waiting so we interleave fast, 2 once H1 done!)
        if not world_record_found():
            take_n = 1 if h1_queue else 2
            batch_survs = pop_h2_t2(max_take=take_n)
            for idx, s in enumerate(batch_survs):
                h2_t2_done_hashes.add(s.dom_hash)
                summary_state["survivors_by_group"] = {g: len(surv_buckets[g]) for g in ("H2_CROSS", "H2_ROT", "H2_538X")}
                mix = "kc" if ((len(h2_t2_results) + idx) % 2 == 0) else "kcl"
                hit = run_painless_job(
                    cid=s.cid, wave_group=s.wave_group, wave=s.wave,
                    dom_masks=s.dom_masks, dom_hash=s.dom_hash, avg_dom=s.avg_dom,
                    parents=s.parents, meta_extra=s.meta, cpus=cpus,
                    timeout_sec=h2_tier2_budget_sec(s.avg_dom), mix=mix, log_path=HA_T2_LOG,
                    results_list=h2_t2_results, summary_state=summary_state, stage_prefix="H2_T2",
                )
                summary_state["h2_t2_done"] = len(h2_t2_results)
                summary_state["h2_t2_unsat"] = sum(1 for r in h2_t2_results if r["status"] == "UNSAT")
                summary_state["h2_t2_timeout"] = sum(1 for r in h2_t2_results if r["status"] == "TIMEOUT")
                summary_state["h2_t2_results"] = h2_t2_results[-15:]
                update_live(summary_state)
                if hit:
                    return 0

        if h1_queue:
            h1_turn_next = True

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
