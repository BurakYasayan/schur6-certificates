#!/usr/bin/env python3
"""Front F-A (12 Cores, Phase 4F): 2-Tier Chen-Zhu-Long Family F5 Domain-Restricted SAT
+ Live Soft-Melt Pool Ingestion + Auto-Rollover to 426v/432v Adaptive CnC.

Architecture:
  - Z_M^* Unit-Group & S_6 Color Equivalence Filter across all N=539 c=1 (987+) and N=538 c=0 (1,021+5) pools.
  - Strict avg_dom Quality Gate: 2.0 <= avg_dom <= 3.5 (targeted conflict + 270-band wildcards if < 2.0; reject > 3.5).
  - Exact 6! (720-perm) optimal color alignment (exact Hungarian optimum for K=6).
  - Strictly non-modular standard Schur x + y = z (including 2x = z), --no-amo, ZERO mirror lock, ZERO mid0 lock, ZERO Sinz.
  - 3 Priority Candidate Waves:
      * Wave F1 (Priority 1): Cross-Basin Union of 2..4 disjoint-conflict N=539 c=1 ancestors (Soft-Melt non-2x=z first!).
      * Wave F2 (Priority 2): Family F5 Unit-Multiplier Rotation Union c_m(x) = c(m*x mod M), M in {539..543}.
      * Wave F3 (Priority 3): N=538 Cross-Extension Union (3..4 diverse N=538 c=0 + wildcards on [530..539] & [262..278]).
  - 2-Tier Zero-Waste Solver:
      * Tier 1: 12 parallel CaDiCaL/Kissat workers (180s limit/candidate). Fast UNSAT discarded; 180s survivors queued.
      * Tier 2: 12c PaInleSS deep execution (25-45 min/survivor) triggered whenever >=3 survivors accumulate or every 100-candidate batch.
  - Live Ingestion: Continuously watches checkpoints/c1_n539_4f_*.txt from Front F-B and injects new basins at top priority.
  - Auto-Rollover: If all F5 waves saturate, hands all 12 cores to logs/cnc_4d/ 426v (M=569) & 432v (M=577) Adaptive CnC.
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
import subprocess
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

from adaptive_cnc import _atomic_write_json, _now_iso, run_adaptive_cnc
from front1_antipal_screen import S6_CLASSES, build_general_twisted_cnf, decode_general_twisted
from front1_cnc_painless import solve_cnf_painless
from record_guard import check_and_record_candidate, world_record_found
from sat_common import (
    CHECKPOINTS_DIR,
    PROJECT_ROOT,
    find_schur_conflicts,
    load_coloring,
    solve_cnf_file,
    double_verify,
    write_dimacs,
)

LOG_DIR = PROJECT_ROOT / "logs" / "phase4f"
CNC_4D_DIR = PROJECT_ROOT / "logs" / "cnc_4d"
FA_TIER1_LOG = LOG_DIR / "front_f_a_tier1.jsonl"
FA_TIER2_LOG = LOG_DIR / "front_f_a_tier2.jsonl"
FA_CNC_LOG = LOG_DIR / "front_f_a_cnc_results.jsonl"
FA_LIVE = LOG_DIR / "front_f_a_live.json"
EVOLVED_538_GZ = PROJECT_ROOT / "seeds" / "refs" / "Schur-Number-6" / "evolve538" / "evolved_words.txt.gz"

ALL_PERMS_6: list[tuple[int, ...]] = list(itertools.permutations(range(6)))
FULL_MASK = (1 << 6) - 1  # 63 (colors 0..5)

# Precomputed Schur triple index arrays for N=538 and N=539 for fast CNF construction
_SCHUR_CACHE: dict[int, tuple[list[tuple[int, int]], list[tuple[int, int, int]]]] = {}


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
    if FA_LIVE.exists():
        try:
            prev = json.loads(FA_LIVE.read_text(encoding="utf-8"))
        except Exception:
            prev = {}
    prev.update(patch)
    prev["updated_utc"] = _now_iso()
    _atomic_write_json(FA_LIVE, prev)


# =============================================================================
# 1. Exact Color Canonicalization, Palindrome Axis, and Z_M^* Orbit Signature
# =============================================================================

def best_pal_axis(arr0: np.ndarray, moduli: tuple[int, ...] = (539, 540, 541, 542, 543)) -> tuple[int, float]:
    n = len(arr0)
    best_m = moduli[0]
    best_r = -1.0
    for m in moduli:
        lo = max(1, m - n)
        hi = min(n, (m - 1) // 2)
        if hi < lo:
            continue
        xs = np.arange(lo - 1, hi, dtype=np.int32)
        ys = (m - 1) - xs - 1  # (m - x) - 1 where x = xs + 1
        r = float(np.mean(arr0[xs] == arr0[ys]))
        if r > best_r:
            best_r = r
            best_m = m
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
    """First-appearance canonicalization mapping colors 0..5 -> 0..5; sentinel 6 stays 6."""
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


_UNIT_CACHE: dict[int, list[int]] = {}
_UNIT_IDX16_CACHE: dict[tuple[int, int], np.ndarray] = {}


def get_units(m: int) -> list[int]:
    if m not in _UNIT_CACHE:
        _UNIT_CACHE[m] = [u for u in range(1, m) if math.gcd(u, m) == 1]
    return _UNIT_CACHE[m]


def zm_orbit_signature(arr0: np.ndarray, m: int) -> bytes:
    """100% EXACT Z_M^* x S_6 canonical orbit signature of arr0 (0-indexed colors 0..5).

    Uses 16-prefix vectorized pruning: the global lex-min over all u in Z_M^* MUST achieve
    the minimum canonicalized 16-entry prefix, then evaluates full length ONLY on tying u's.
    """
    n = len(arr0)
    units = get_units(m)
    padded = np.empty(m, dtype=np.uint8)
    padded.fill(6)
    lim = min(n, m - 1)
    padded[1 : lim + 1] = arr0[:lim]

    key = (m, n)
    if key not in _UNIT_IDX16_CACHE:
        u_arr = np.asarray(units, dtype=np.int32)[:, None]
        xs16 = np.arange(1, 17, dtype=np.int32)[None, :]
        _UNIT_IDX16_CACHE[key] = (u_arr * xs16) % m
    idx16 = _UNIT_IDX16_CACHE[key]
    mat16 = padded[idx16]  # shape (phi(m), 16)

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
        seq = padded[(u * xs_full) % m]
        cand = canonicalize_colors_bytes(seq)
        if best_full is None or cand < best_full:
            best_full = cand
    assert best_full is not None
    return hashlib.blake2b(best_full, digest_size=16).digest()


def rotate_unit(arr0: np.ndarray, m: int, u: int, target_n: int) -> np.ndarray:
    """Compute c_u(x) = arr0[(u*x mod m) - 1] for x=1..target_n; out-of-range gets 6 (wildcard)."""
    n = len(arr0)
    padded = np.full(m, 6, dtype=np.uint8)
    lim = min(n, m - 1)
    padded[1 : lim + 1] = arr0[:lim]
    xs = np.arange(1, target_n + 1, dtype=np.int32)
    return padded[(u * xs) % m]


# =============================================================================
# 2. Exact 6! Optimal Color Alignment & Domain Union + avg_dom Quality Gate
# =============================================================================

def align_colors_exact(ref0: np.ndarray, col0: np.ndarray) -> tuple[np.ndarray, float]:
    """Exact optimal color alignment (exhaustive over 6! = 720 perms) maximizing overlap on valid positions.

    Colors are in 0..5; sentinel 6 denotes wildcard/missing and stays 6.
    Returns (aligned_col0, overlap_ratio).
    """
    n = min(len(ref0), len(col0))
    r = ref0[:n]
    c = col0[:n]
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

    # inv_map[old_color_in_col] = target_color_in_ref
    inv_map = np.full(7, 6, dtype=np.uint8)
    for ref_c, col_c in enumerate(best_perm):
        inv_map[col_c] = ref_c
    return inv_map[col0], best_score / float(tot)


def build_gated_domain_masks(
    aligned_cols: list[np.ndarray],
    target_n: int,
    conflict_nodes: set[int] | None = None,
    forced_wildcards: set[int] | None = None,
    min_avg_dom: float = 2.0,
    max_avg_dom: float = 3.5,
) -> tuple[list[int] | None, float, int]:
    """Build 1-indexed bitmasks dom[1..target_n] with strict 2.0 <= avg_dom <= 3.5 gate.

    If raw avg_dom < min_avg_dom, applies targeted wildcards ONLY on:
      1. conflict_nodes (and their +/-1 / 2x neighbors),
      2. critical center nodes around 270 (12..24 nodes: 270, 269, 271, ..., 258..282),
      3. 180, 360 and right tail [target_n-5..target_n],
    stopping as soon as avg_dom >= min_avg_dom + 0.03.
    Returns (dom_masks_1idx or None, avg_dom, wildcard_count).
    """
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

    if avg < min_avg_dom:
        # Ordered priority list of targeted wildcards: conflict triples first, then 270-band (25 nodes), then 180/360 & tail
        priority_nodes: list[int] = []
        seen_p: set[int] = set()

        def _add_node(u: int) -> None:
            if 1 <= u <= target_n and u not in seen_p:
                seen_p.add(u)
                priority_nodes.append(u)

        if conflict_nodes:
            for u in sorted(conflict_nodes):
                _add_node(u)
            for u in sorted(conflict_nodes):
                for nb in (u - 1, u + 1, 2 * u, u // 2, target_n + 1 - u):
                    _add_node(nb)
        # 270 center band (25 nodes radiating outward from 270)
        mid = target_n // 2 + 1  # 270 for N=539
        _add_node(mid)
        for d in range(1, 13):
            _add_node(mid - d)
            _add_node(mid + d)
        # 180/360 crack & right edge
        for u in (180, 360, target_n, target_n - 1, target_n - 2, target_n - 3, target_n - 4, target_n - 5):
            _add_node(u)
        # Also allow expanding 270 band slightly if conflict+270 needed a few more nodes (cap <= 48 targeted wildcards)
        for d in range(13, 21):
            _add_node(mid - d)
            _add_node(mid + d)

        max_extra_wc = 48
        added = 0
        for u in priority_nodes:
            if avg >= min_avg_dom + 0.03 or added >= max_extra_wc:
                break
            if dom[u] != FULL_MASK:
                dom[u] = FULL_MASK
                wc_count += 1
                added += 1
                avg = _avg_dom()

    if avg < min_avg_dom or avg > max_avg_dom:
        return None, avg, wc_count
    if any(dom[x] == 0 for x in range(1, target_n + 1)):
        return None, avg, wc_count
    return dom, avg, wc_count


# =============================================================================
# 3. Domain-Restricted Non-Modular Schur CNF Builder & Decoder (--no-amo)
# =============================================================================

def build_f5_domain_cnf(dom_masks: list[int], target_n: int) -> dict[str, Any]:
    """Build strictly non-modular, --no-amo, ZERO-Sinz, ZERO-mirror-lock CNF for Family F5 domains."""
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
    # 2x = z clauses (binary)
    for x, z in doubles:
        cm = dom_masks[x] & dom_masks[z]
        if not cm:
            continue
        vx = var_map[x]
        vz = var_map[z]
        for c in range(6):
            if (cm >> c) & 1:
                clauses.append((-vx[c], -vz[c]))

    # x + y = z (x < y) clauses (ternary)
    for x, y, z in triples:
        cm = dom_masks[x] & dom_masks[y] & dom_masks[z]
        if not cm:
            continue
        vx = var_map[x]
        vy = var_map[y]
        vz = var_map[z]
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
    """Decode 1-indexed colors (1..6) from --no-amo SAT model."""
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
    b = bytes(dom_masks[1 : target_n + 1])
    return hashlib.sha256(b).hexdigest()[:20]


# =============================================================================
# 4. Ancestor Pool Loading & Z_M^* Deduplication (539 c=1 & 538 c=0)
# =============================================================================

@dataclass
class BasinRecord:
    uid: str
    source: str
    n: int
    arr0: np.ndarray  # uint8 colors 0..5
    priority: int  # 0 = 4f/4e soft-melt, 1 = 4d/4c/r3-8, 2 = 4b, 3 = 538 c=0
    best_m: int
    best_pal: float
    max_q: int
    conflicts: list[tuple[int, int, int, int]] = field(default_factory=list)
    conf_nodes: set[int] = field(default_factory=set)
    is_non2x: bool = False


def load_539_c1_ancestors(seen_paths: set[str], existing_orbits: set[bytes]) -> tuple[list[BasinRecord], dict[str, int]]:
    """Load & Z_M^*-deduplicate N=539 c=1 checkpoints, prioritizing Phase 4F/4E Soft-Melt semi-palindromic basins."""
    all_files = sorted(CHECKPOINTS_DIR.glob("c1_n539_*.txt"))

    def _file_prio(p: Path) -> tuple[int, float]:
        name = p.name
        mtime = -p.stat().st_mtime
        if "_4f_" in name:
            return (0, mtime)
        if "_4e_" in name:
            return (1, mtime)
        if "_4d_" in name or "_4c_" in name:
            return (2, mtime)
        if "_r" in name:
            return (3, mtime)
        return (4, mtime)

    all_files.sort(key=_file_prio)
    stats = {"scanned": 0, "valid_c1": 0, "zm_dedup_dropped": 0, "new_ancestors": 0}
    ancestors: list[BasinRecord] = []

    for p in all_files:
        sp = str(p)
        if sp in seen_paths:
            continue
        seen_paths.add(sp)
        stats["scanned"] += 1
        try:
            col, _ = load_coloring(p, max_colors=6, expected_n=539)
        except Exception:
            continue
        confs = find_schur_conflicts(col)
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
        name = p.name
        if "_4f_" in name or "_4e_" in name:
            prio = 0
        elif "_4d_" in name or "_4c_" in name or "_r" in name:
            prio = 1
        else:
            prio = 2

        rec = BasinRecord(
            uid=p.stem,
            source=name,
            n=539,
            arr0=arr0,
            priority=prio,
            best_m=best_m,
            best_pal=best_pal,
            max_q=max_first_color(arr0),
            conflicts=confs,
            conf_nodes={x, y, z},
            is_non2x=is_non2x,
        )
        ancestors.append(rec)
        stats["new_ancestors"] += 1
    return ancestors, stats


def load_538_c0_ancestors(max_diverse: int = 80) -> tuple[list[BasinRecord], dict[str, int]]:
    """Load 1,021 evolved N=538 c=0 + 5 canonical seeds/s6_538*.txt, Z_539^*-deduplicate, pick maximally diverse core."""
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
                    uid = parts[0]
                    arr0 = np.fromiter((ord(ch) - 48 for ch in parts[2]), dtype=np.uint8, count=538)
                    if arr0.max() < 6:
                        raw_items.append((uid, arr0))

    orbits: set[bytes] = set()
    unique: list[BasinRecord] = []
    for uid, arr0 in raw_items:
        sig = zm_orbit_signature(arr0, 539)
        if sig in orbits:
            continue
        orbits.add(sig)
        bm, bp = best_pal_axis(arr0, (539, 540, 541))
        unique.append(
            BasinRecord(
                uid=uid,
                source=uid,
                n=538,
                arr0=arr0,
                priority=3,
                best_m=bm,
                best_pal=bp,
                max_q=max_first_color(arr0),
            )
        )

    # Furthest-point greedy selection by aligned overlap so Wave F3 gets maximally diverse parents!
    if len(unique) <= max_diverse:
        selected = unique
    else:
        selected = [unique[0]]
        remaining = unique[1:]
        # Track max overlap of each remaining item with any item in `selected`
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

    stats = {
        "raw_538_loaded": len(raw_items),
        "zm539_unique": len(unique),
        "selected_diverse_core": len(selected),
    }
    return selected, stats


def select_diverse_539_core(all_539: list[BasinRecord], max_core: int = 90) -> list[BasinRecord]:
    """Keep ALL priority 0..1 (4f/4e/4d/4c/r3-8) + maximally diverse priority 2 (4b) basins."""
    must_keep = [b for b in all_539 if b.priority <= 1]
    rest = [b for b in all_539 if b.priority > 1]
    # Sort must_keep: 4f/4e non-2x=z first, then 4f/4e other, then 4d/4c/r3-8
    must_keep.sort(key=lambda b: (b.priority, 0 if b.is_non2x else 1, b.best_pal))

    selected = list(must_keep)
    if rest and len(selected) < max_core:
        rng = random.Random(4042026)
        # Pre-filter rest to a candidate pool of up to 240 spanning distinct conflict locations
        by_conf: dict[tuple[int, int], BasinRecord] = {}
        for b in rest:
            ck = (b.conflicts[0][0], b.conflicts[0][1])
            if ck not in by_conf or b.best_pal < by_conf[ck].best_pal:
                by_conf[ck] = b
        pool = list(by_conf.values())
        if len(pool) < 160:
            extra = [b for b in rest if b not in pool]
            rng.shuffle(extra)
            pool.extend(extra[: max(0, 200 - len(pool))])
        else:
            rng.shuffle(pool)
            pool = pool[:220]

        if not selected and pool:
            selected.append(pool.pop(0))
        max_ov = [max(align_colors_exact(s.arr0, r.arr0)[1] for s in selected[:12]) for r in pool]
        while len(selected) < max_core and pool:
            idx = min(range(len(pool)), key=lambda i: max_ov[i])
            picked = pool.pop(idx)
            max_ov.pop(idx)
            if len(selected) == 0 or align_colors_exact(selected[-1].arr0, picked.arr0)[1] < 0.94:
                selected.append(picked)
                for i, r in enumerate(pool):
                    ov = align_colors_exact(picked.arr0, r.arr0)[1]
                    if ov > max_ov[i]:
                        max_ov[i] = ov
    return selected


# =============================================================================
# 5. Candidate Spec & 3-Wave Generator (F1 Cross-Basin, F2 Unit-Mult, F3 538-Ext)
# =============================================================================

@dataclass
class F5Candidate:
    cid: str
    wave: str  # "F1", "F2", "F3", "F1_LIVE", "F2_LIVE"
    target_n: int
    dom_masks: list[int]
    dom_hash: str
    avg_dom: float
    wildcards: int
    parents: list[str]
    meta: dict[str, Any]


def make_f1_candidate(
    basins: list[BasinRecord],
    seen_hashes: set[str],
    wave_label: str = "F1",
    min_avg: float = 2.0,
    max_avg: float = 3.5,
) -> F5Candidate | None:
    ref = basins[0]
    aligned = [ref.arr0]
    overlaps: list[float] = []
    conf_nodes = set(ref.conf_nodes)
    for b in basins[1:]:
        al, ov = align_colors_exact(ref.arr0, b.arr0)
        aligned.append(al)
        overlaps.append(round(ov, 4))
        conf_nodes.update(b.conf_nodes)

    dom, avg, wc = build_gated_domain_masks(
        aligned, target_n=539, conflict_nodes=conf_nodes, min_avg_dom=min_avg, max_avg_dom=max_avg
    )
    if dom is None:
        return None
    dh = domain_hash(dom, 539)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return F5Candidate(
        cid=f"{wave_label}_{dh[:10]}",
        wave=wave_label,
        target_n=539,
        dom_masks=dom,
        dom_hash=dh,
        avg_dom=round(avg, 4),
        wildcards=wc,
        parents=[b.uid for b in basins],
        meta={
            "k_parents": len(basins),
            "overlaps": overlaps,
            "confs": [b.conflicts[0][:3] for b in basins if b.conflicts],
            "pals": [round(b.best_pal, 4) for b in basins],
            "non2x_cnt": sum(1 for b in basins if b.is_non2x),
        },
    )


def make_f2_candidates_for_parent(
    parent: BasinRecord,
    target_n: int,
    seen_hashes: set[str],
    moduli: tuple[int, ...] = (539, 540, 541, 542, 543),
    max_per_parent: int = 32,
    wave_label: str = "F2",
    rng: random.Random | None = None,
) -> list[F5Candidate]:
    """Wave F2: Unit-multiplier rotation union c_m(x) = c(m*x mod M), gcd(m, M)=1, aligned via exact 6!."""
    rgen = rng or random.Random(hash(parent.uid) & 0xFFFFFFFF)
    out: list[F5Candidate] = []
    # Extend base parent to target_n (sentinel 6 if parent.n < target_n)
    base = np.full(target_n, 6, dtype=np.uint8)
    base[: min(parent.n, target_n)] = parent.arr0[: min(parent.n, target_n)]

    mod_order = list(moduli)
    if parent.best_m in mod_order:
        mod_order.remove(parent.best_m)
        mod_order.insert(0, parent.best_m)

    for m in mod_order:
        if len(out) >= max_per_parent:
            break
        units = [u for u in get_units(m) if u != 1 and u != m - 1]
        rgen.shuffle(units)
        # Screen up to 72 units to find ones with sweet-spot aligned overlap [0.22 .. 0.84]
        good_rots: list[tuple[int, np.ndarray, float]] = []
        for u in units[:80]:
            rot = rotate_unit(parent.arr0, m, u, target_n)
            al, ov = align_colors_exact(base, rot)
            if 0.22 <= ov <= 0.86:
                good_rots.append((u, al, ov))
            if len(good_rots) >= 18:
                break
        if not good_rots:
            continue
        # Sort by closeness to ideal pair/triple overlap (~0.45..0.68)
        good_rots.sort(key=lambda t: abs(t[2] - 0.56))

        # 2-copy unions {base, rot_u} (usually avg_dom ~ 1.4..1.8 -> targeted wildcards lift to ~2.03 if close, else 3-copy!)
        for u1, al1, ov1 in good_rots[:6]:
            if len(out) >= max_per_parent:
                break
            dom, avg, wc = build_gated_domain_masks(
                [base, al1], target_n=target_n, conflict_nodes=parent.conf_nodes, min_avg_dom=2.0, max_avg_dom=3.5
            )
            if dom is not None:
                dh = domain_hash(dom, target_n)
                if dh not in seen_hashes:
                    seen_hashes.add(dh)
                    out.append(
                        F5Candidate(
                            cid=f"{wave_label}_M{m}_{dh[:10]}",
                            wave=wave_label,
                            target_n=target_n,
                            dom_masks=dom,
                            dom_hash=dh,
                            avg_dom=round(avg, 4),
                            wildcards=wc,
                            parents=[parent.uid],
                            meta={"M": m, "units": [1, u1], "overlaps": [round(ov1, 4)]},
                        )
                    )

        # 3-copy unions {base, rot_u1, rot_u2} -> natural avg_dom ~ 2.0..2.9!
        for i in range(min(8, len(good_rots))):
            for j in range(i + 1, min(10, len(good_rots))):
                if len(out) >= max_per_parent:
                    break
                u1, al1, ov1 = good_rots[i]
                u2, al2, ov2 = good_rots[j]
                dom, avg, wc = build_gated_domain_masks(
                    [base, al1, al2],
                    target_n=target_n,
                    conflict_nodes=parent.conf_nodes,
                    min_avg_dom=2.0,
                    max_avg_dom=3.5,
                )
                if dom is not None:
                    dh = domain_hash(dom, target_n)
                    if dh not in seen_hashes:
                        seen_hashes.add(dh)
                        out.append(
                            F5Candidate(
                                cid=f"{wave_label}_M{m}_{dh[:10]}",
                                wave=wave_label,
                                target_n=target_n,
                                dom_masks=dom,
                                dom_hash=dh,
                                avg_dom=round(avg, 4),
                                wildcards=wc,
                                parents=[parent.uid],
                                meta={"M": m, "units": [1, u1, u2], "overlaps": [round(ov1, 4), round(ov2, 4)]},
                            )
                        )

        # 4-copy unions {base, rot_u1, rot_u2, rot_u3} -> natural avg_dom ~ 2.4..3.4!
        for i in range(min(5, len(good_rots))):
            for j in range(i + 1, min(7, len(good_rots))):
                for k in range(j + 1, min(9, len(good_rots))):
                    if len(out) >= max_per_parent:
                        break
                    u1, al1, ov1 = good_rots[i]
                    u2, al2, ov2 = good_rots[j]
                    u3, al3, ov3 = good_rots[k]
                    dom, avg, wc = build_gated_domain_masks(
                        [base, al1, al2, al3],
                        target_n=target_n,
                        conflict_nodes=parent.conf_nodes,
                        min_avg_dom=2.0,
                        max_avg_dom=3.5,
                    )
                    if dom is not None:
                        dh = domain_hash(dom, target_n)
                        if dh not in seen_hashes:
                            seen_hashes.add(dh)
                            out.append(
                                F5Candidate(
                                    cid=f"{wave_label}_M{m}_{dh[:10]}",
                                    wave=wave_label,
                                    target_n=target_n,
                                    dom_masks=dom,
                                    dom_hash=dh,
                                    avg_dom=round(avg, 4),
                                    wildcards=wc,
                                    parents=[parent.uid],
                                    meta={
                                        "M": m,
                                        "units": [1, u1, u2, u3],
                                        "overlaps": [round(ov1, 4), round(ov2, 4), round(ov3, 4)],
                                    },
                                )
                            )
    return out


def make_f3_candidate(
    sols538: list[BasinRecord],
    target_n: int,
    seen_hashes: set[str],
    min_avg: float = 2.0,
    max_avg: float = 3.5,
) -> F5Candidate | None:
    """Wave F3: Union of 3..4 diverse N=538 c=0 solutions with [530..539] and [262..278] full 6-color wildcards."""
    ref = sols538[0]
    aligned = [ref.arr0]
    overlaps: list[float] = []
    for b in sols538[1:]:
        al, ov = align_colors_exact(ref.arr0, b.arr0)
        aligned.append(al)
        overlaps.append(round(ov, 4))

    wc_set = set(range(530, target_n + 1)) | set(range(262, 279))
    dom, avg, wc = build_gated_domain_masks(
        aligned, target_n=target_n, forced_wildcards=wc_set, min_avg_dom=min_avg, max_avg_dom=max_avg
    )
    if dom is None:
        return None
    dh = domain_hash(dom, target_n)
    if dh in seen_hashes:
        return None
    seen_hashes.add(dh)
    return F5Candidate(
        cid=f"F3_{dh[:10]}",
        wave="F3",
        target_n=target_n,
        dom_masks=dom,
        dom_hash=dh,
        avg_dom=round(avg, 4),
        wildcards=wc,
        parents=[b.uid for b in sols538],
        meta={"k_parents": len(sols538), "overlaps": overlaps},
    )


def build_wave_queues(
    core_539: list[BasinRecord],
    core_538: list[BasinRecord],
    seen_hashes: set[str],
    seed: int = 20261203,
) -> tuple[list[F5Candidate], list[F5Candidate], list[F5Candidate]]:
    """Pre-generate rich, high-priority Wave F1, F2, F3 queues all passing strict 2.0 <= avg_dom <= 3.5."""
    rng = random.Random(seed)
    soft_melt = [b for b in core_539 if b.priority == 0]
    top_539 = [b for b in core_539 if b.priority <= 1]
    other_539 = [b for b in core_539 if b.priority > 1]

    # --- WAVE F1: Cross-Basin Unions (Disjoint conflicts, Soft-Melt non-2x=z highest priority!) ---
    q_f1: list[F5Candidate] = []
    # 1a. All 2-, 3-, and 4-way combinations among Soft-Melt + top_539 with disjoint conflicts
    sm_and_top = soft_melt + [b for b in top_539 if b not in soft_melt][:24]
    # 2-way (when overlap is low enough that avg_dom >= 2.0 with targeted wildcards)
    for i in range(len(sm_and_top)):
        for j in range(i + 1, len(sm_and_top)):
            a, b = sm_and_top[i], sm_and_top[j]
            if a.conf_nodes & b.conf_nodes:
                continue
            cand = make_f1_candidate([a, b], seen_hashes, "F1")
            if cand is not None:
                q_f1.append(cand)
    # 3-way anchored on Soft-Melt basins (usually lands cleanly in avg_dom ~ 2.1..3.1!)
    for a in soft_melt:
        partners = [b for b in core_539 if b.uid != a.uid and not (a.conf_nodes & b.conf_nodes)]
        # Prioritize other soft-melt & top_539 first, then diverse others
        rng.shuffle(partners[len(top_539) :])
        for idx_i in range(min(22, len(partners))):
            b = partners[idx_i]
            for idx_j in range(idx_i + 1, min(32, len(partners))):
                c = partners[idx_j]
                if b.conf_nodes & c.conf_nodes:
                    continue
                cand = make_f1_candidate([a, b, c], seen_hashes, "F1")
                if cand is not None:
                    q_f1.append(cand)
                if len(q_f1) >= 420:
                    break
            if len(q_f1) >= 420:
                break
    # 4-way unions anchored on Soft-Melt + diverse 539 basins
    pool_all = list(core_539)
    for _ in range(1800):
        if len(q_f1) >= 900:
            break
        k = rng.choice([3, 4])
        if soft_melt and rng.random() < 0.70:
            chosen = [rng.choice(soft_melt)]
        else:
            chosen = [rng.choice(pool_all)]
        tries = 0
        while len(chosen) < k and tries < 25:
            tries += 1
            cand_b = rng.choice(pool_all)
            if any(cand_b.uid == u.uid or (cand_b.conf_nodes & u.conf_nodes) for u in chosen):
                continue
            chosen.append(cand_b)
        if len(chosen) == k:
            cand = make_f1_candidate(chosen, seen_hashes, "F1")
            if cand is not None:
                q_f1.append(cand)

    # Sort F1: Soft-Melt non-2x=z count desc, then avg_dom closeness to 2.65
    q_f1.sort(key=lambda c: (-c.meta.get("non2x_cnt", 0), abs(c.avg_dom - 2.65)))

    # --- WAVE F2: Family F5 Unit-Multiplier Rotation Unions ---
    q_f2: list[F5Candidate] = []
    f2_parents: list[BasinRecord] = []
    f2_parents.extend(soft_melt)
    f2_parents.extend([b for b in top_539 if b not in soft_melt][:16])
    f2_parents.extend(other_539[:12])
    f2_parents.extend(core_538[:14])
    for p in f2_parents:
        lim = 26 if p.priority == 0 else (14 if p.priority <= 1 else 8)
        q_f2.extend(make_f2_candidates_for_parent(p, 539, seen_hashes, max_per_parent=lim, wave_label="F2", rng=rng))

    # --- WAVE F3: N=538 Cross-Extension Unions ---
    q_f3: list[F5Candidate] = []
    if len(core_538) >= 3:
        # Structured combinations among top 20 maximally diverse N=538 solutions
        top538 = core_538[:24]
        for i in range(min(12, len(top538))):
            for j in range(i + 1, min(16, len(top538))):
                for k in range(j + 1, min(20, len(top538))):
                    cand = make_f3_candidate([top538[i], top538[j], top538[k]], 539, seen_hashes)
                    if cand is not None:
                        q_f3.append(cand)
                    if len(q_f3) >= 220:
                        break
                if len(q_f3) >= 220:
                    break
            if len(q_f3) >= 220:
                break
        # Additional diverse 3- and 4-way samples across all core_538
        for _ in range(1200):
            if len(q_f3) >= 480:
                break
            k = rng.choice([3, 4])
            picks = rng.sample(core_538, k)
            cand = make_f3_candidate(picks, 539, seen_hashes)
            if cand is not None:
                q_f3.append(cand)

    return q_f1, q_f2, q_f3


# =============================================================================
# 6. Tier-1 Worker Function (Single CaDiCaL/Kissat 180s Subprocess)
# =============================================================================

def _tier1_solve_worker(task: dict[str, Any]) -> dict[str, Any]:
    """Isolated process worker: builds DIMACS CNF in TemporaryDirectory, solves via CaDiCaL/Kissat, deletes CNF."""
    dom_masks = task["dom_masks"]
    target_n = int(task["target_n"])
    solver = str(task["solver"])
    timeout_sec = float(task["timeout_sec"])
    seed = int(task["seed"])

    t0 = time.monotonic()
    meta = build_f5_domain_cnf(dom_masks, target_n)
    if meta.get("trivial_unsat"):
        return {
            "cid": task["cid"],
            "wave": task["wave"],
            "dom_hash": task["dom_hash"],
            "avg_dom": task["avg_dom"],
            "wildcards": task["wildcards"],
            "parents": task["parents"],
            "meta": task["meta"],
            "solver": solver,
            "status": "UNSAT",
            "trivial": True,
            "num_vars": 0,
            "num_clauses": 0,
            "conflicts": 0,
            "wall_sec": round(time.monotonic() - t0, 4),
            "coloring": None,
        }

    with tempfile.TemporaryDirectory(prefix="f5_t1_") as td:
        cnf_path = Path(td) / "f5.cnf"
        write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])
        res = solve_cnf_file(cnf_path, solver=solver, timeout_sec=timeout_sec, seed=seed)

    coloring = None
    if res["status"] == "SAT":
        coloring = decode_f5_model(res["true_vars"], meta["var_map"], target_n)

    return {
        "cid": task["cid"],
        "wave": task["wave"],
        "dom_hash": task["dom_hash"],
        "avg_dom": task["avg_dom"],
        "wildcards": task["wildcards"],
        "parents": task["parents"],
        "meta": task["meta"],
        "solver": solver,
        "status": res["status"],
        "trivial": False,
        "num_vars": meta["num_vars"],
        "num_clauses": meta["num_clauses"],
        "conflicts": res.get("conflicts"),
        "decisions": res.get("decisions"),
        "wall_sec": round(time.monotonic() - t0, 3),
        "coloring": coloring,
    }


# =============================================================================
# 7. Smoke Test (< 45s): Prove Family F5 Finds N=538 c=0 with avg_dom in [2.0..3.5]
# =============================================================================

def selftest() -> int:
    t0 = time.monotonic()
    print("[F5-SELFTEST] 1. Loading & Z_539^*-deduplicating N=538 c=0 pool...", flush=True)
    core_538, st538 = load_538_c0_ancestors(max_diverse=18)
    print(f"  538 pool stats: {st538}", flush=True)
    if len(core_538) < 4:
        print("FAIL: insufficient 538 ancestors", flush=True)
        return 1

    # 2. Verify avg_dom gate rejects > 3.5 and enforces [2.0 .. 3.5]
    full_cols = [np.full(538, c, dtype=np.uint8) for c in range(4)]
    dom_wide, avg_wide, _ = build_gated_domain_masks(full_cols, 538, min_avg_dom=2.0, max_avg_dom=3.5)
    assert dom_wide is None and avg_wide > 3.5, f"Expected wide reject, got avg={avg_wide}"
    print(f"  Gate check: wide avg_dom={avg_wide:.2f} -> cleanly REJECTED!", flush=True)

    # 3. Test Wave F2 (unit-multiplier rotation union on N=538) -> MUST solve SAT with c=0 and 2.0 <= avg_dom <= 3.5!
    seen: set[str] = set()
    f2_538 = make_f2_candidates_for_parent(core_538[0], 538, seen, moduli=(539,), max_per_parent=4, wave_label="F2_538")
    assert f2_538, "Wave F2 produced 0 gated candidates on N=538!"
    cand_f2 = f2_538[0]
    assert 2.0 <= cand_f2.avg_dom <= 3.5, f"F2 avg_dom out of gate: {cand_f2.avg_dom}"
    print(f"  Wave F2 N=538 test: {cand_f2.cid} avg_dom={cand_f2.avg_dom} wc={cand_f2.wildcards} meta={cand_f2.meta}", flush=True)
    res_f2 = _tier1_solve_worker(
        {
            "cid": cand_f2.cid,
            "wave": cand_f2.wave,
            "target_n": 538,
            "dom_masks": cand_f2.dom_masks,
            "dom_hash": cand_f2.dom_hash,
            "avg_dom": cand_f2.avg_dom,
            "wildcards": cand_f2.wildcards,
            "parents": cand_f2.parents,
            "meta": cand_f2.meta,
            "solver": "cadical",
            "timeout_sec": 20.0,
            "seed": 42,
        }
    )
    assert res_f2["status"] == "SAT" and res_f2["coloring"] is not None, f"F2 N=538 failed: {res_f2['status']}"
    confs_f2 = find_schur_conflicts(res_f2["coloring"])
    assert len(confs_f2) == 0, f"F2 N=538 decoded conflicts: {len(confs_f2)}"
    with tempfile.TemporaryDirectory(prefix="f5_vfy_") as td:
        vf = Path(td) / "test538.txt"
        vf.write_text(" ".join(str(c) for c in res_f2["coloring"]) + "\n", encoding="utf-8")
        vinfo = double_verify(vf, expected_n=538, max_colors=6, count_all=True)
        assert vinfo["ok"], f"Double verify failed: {vinfo}"
    print(
        f"  OK Wave F2 N=538 SAT! vars={res_f2['num_vars']} cls={res_f2['num_clauses']} "
        f"wall={res_f2['wall_sec']}s verify_c=0 (verify.py + ./src/verify PASS!)",
        flush=True,
    )

    # 4. Test Wave F3 (cross-solution union on N=538) -> MUST solve SAT with c=0 and 2.0 <= avg_dom <= 3.5!
    cand_f3 = None
    for i in range(len(core_538)):
        for j in range(i + 1, len(core_538)):
            for k in range(j + 1, len(core_538)):
                c3 = make_f3_candidate([core_538[i], core_538[j], core_538[k]], 538, seen)
                if c3 is not None:
                    cand_f3 = c3
                    break
            if cand_f3:
                break
        if cand_f3:
            break
    assert cand_f3 is not None, "Wave F3 produced 0 gated candidates on N=538!"
    assert 2.0 <= cand_f3.avg_dom <= 3.5
    res_f3 = _tier1_solve_worker(
        {
            "cid": cand_f3.cid,
            "wave": "F3_538",
            "target_n": 538,
            "dom_masks": cand_f3.dom_masks,
            "dom_hash": cand_f3.dom_hash,
            "avg_dom": cand_f3.avg_dom,
            "wildcards": cand_f3.wildcards,
            "parents": cand_f3.parents,
            "meta": cand_f3.meta,
            "solver": "kissat",
            "timeout_sec": 20.0,
            "seed": 43,
        }
    )
    assert res_f3["status"] == "SAT" and res_f3["coloring"] is not None, f"F3 N=538 failed: {res_f3['status']}"
    assert len(find_schur_conflicts(res_f3["coloring"])) == 0
    print(
        f"  OK Wave F3 N=538 SAT! avg_dom={cand_f3.avg_dom} vars={res_f3['num_vars']} cls={res_f3['num_clauses']} "
        f"wall={res_f3['wall_sec']}s verify_c=0!",
        flush=True,
    )

    # 5. Quick check of N=539 c=1 pool dedup & F1/F2/F3 generation
    seen_p: set[str] = set()
    orbits_539: set[bytes] = set()
    anc539, st539 = load_539_c1_ancestors(seen_p, orbits_539)
    core_539 = select_diverse_539_core(anc539, max_core=40)
    qf1, qf2, qf3 = build_wave_queues(core_539, core_538, set())
    print(
        f"  N=539 Pool: {st539} | core539={len(core_539)} | gated queues: F1={len(qf1)} F2={len(qf2)} F3={len(qf3)} "
        f"elapsed={time.monotonic()-t0:.2f}s",
        flush=True,
    )
    assert len(qf1) > 0 and len(qf2) > 0 and len(qf3) > 0
    print("PASS_F5_SELFTEST_538_C0", flush=True)
    return 0


# =============================================================================
# 8. Main 2-Tier Loop (Tier 1 12x CaDiCaL/Kissat 180s -> Tier 2 12c PaInleSS 30-45m)
# =============================================================================

def run_tier2_painless(
    survivors: list[F5Candidate],
    cpus: int,
    tier2_timeout: float,
    tier2_results: list[dict[str, Any]],
    summary_state: dict[str, Any],
) -> bool:
    """Run 12c PaInleSS deep execution on accumulated Tier-1 180s survivors. Returns True if SAT record found."""
    for idx, cand in enumerate(survivors):
        if world_record_found():
            return True
        meta = build_f5_domain_cnf(cand.dom_masks, cand.target_n)
        if meta.get("trivial_unsat"):
            continue
        # Scale timeout between 25m (1500s) and 45m (2700s) based on avg_dom complexity
        t_budget = min(2700.0, max(1500.0, tier2_timeout + (cand.avg_dom - 2.5) * 900.0))
        mix = "kc" if (idx % 2 == 0) else "kcl"
        summary_state["active_stage"] = f"FA_TIER2_12C_PAINLESS_{cand.cid}"
        summary_state["active_tier2"] = {
            "cid": cand.cid,
            "wave": cand.wave,
            "avg_dom": cand.avg_dom,
            "wildcards": cand.wildcards,
            "num_vars": meta["num_vars"],
            "num_clauses": meta["num_clauses"],
            "parents": cand.parents,
            "cpus": cpus,
            "mix": mix,
            "timeout_sec": round(t_budget, 1),
            "started_utc": _now_iso(),
        }
        update_live(summary_state)
        print(
            f"[FrontF-A][Tier2] START 12c PaInleSS {cand.cid} wave={cand.wave} avg_dom={cand.avg_dom} "
            f"vars={meta['num_vars']} cls={meta['num_clauses']} mix={mix} t={t_budget:.0f}s",
            flush=True,
        )
        with tempfile.TemporaryDirectory(prefix="f5_t2_") as td:
            cnf = Path(td) / "f5_t2.cnf"
            write_dimacs(cnf, meta["num_vars"], meta["clauses"])
            res = solve_cnf_painless(cnf, cpus=cpus, timeout_sec=t_budget, solver_mix=mix)

        entry = {
            "cid": cand.cid,
            "wave": cand.wave,
            "dom_hash": cand.dom_hash,
            "avg_dom": cand.avg_dom,
            "wildcards": cand.wildcards,
            "parents": cand.parents,
            "meta": cand.meta,
            "num_vars": meta["num_vars"],
            "num_clauses": meta["num_clauses"],
            "cpus": cpus,
            "mix": mix,
            "timeout_sec": round(t_budget, 1),
            "status": res["status"],
            "wall_sec": res["wall_sec"],
            "ts": time.time(),
        }
        if res["status"] == "SAT":
            col = decode_f5_model(res["true_vars"], meta["var_map"], cand.target_n)
            rec = check_and_record_candidate(col, k=6, source=f"front_fa_tier2_{cand.cid}", meta=entry)
            entry["record"] = rec
            append_log(FA_TIER2_LOG, entry)
            tier2_results.append(entry)
            summary_state["active_stage"] = "RECORD_FOUND"
            summary_state["active_tier2"] = None
            summary_state["tier2_results"] = tier2_results[-20:]
            update_live(summary_state)
            print(f"[FrontF-A][Tier2] !!! WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)
            return True

        print(f"[FrontF-A][Tier2] DONE {cand.cid}: {res['status']} wall={res['wall_sec']}s", flush=True)
        append_log(FA_TIER2_LOG, entry)
        tier2_results.append(entry)
        summary_state["active_tier2"] = None
        summary_state["tier2_done"] = len(tier2_results)
        summary_state["tier2_unsat"] = sum(1 for r in tier2_results if r["status"] == "UNSAT")
        summary_state["tier2_timeout"] = sum(1 for r in tier2_results if r["status"] == "TIMEOUT")
        summary_state["tier2_results"] = tier2_results[-20:]
        update_live(summary_state)
    return False


def main() -> int:
    ap = argparse.ArgumentParser(description="Front F-A (12c): 2-Tier Family F5 Domain-Restricted SAT -> 426v/432v CnC")
    ap.add_argument("--cpus", type=int, default=12)
    ap.add_argument("--tier1-timeout", type=float, default=180.0, help="Tier-1 per-candidate timeout (default 180s)")
    ap.add_argument("--tier2-timeout", type=float, default=1800.0, help="Tier-2 PaInleSS base timeout (default 1800s=30m)")
    ap.add_argument("--survivor-trigger", type=int, default=3, help="Trigger Tier-2 when >= K survivors accumulate")
    ap.add_argument("--batch-size", type=int, default=100, help="Batch size for periodic Tier-2 & live pool refresh")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()

    if args.selftest:
        return selftest()

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    CNC_4D_DIR.mkdir(parents=True, exist_ok=True)
    cpus = args.cpus

    # Resume prior Tier-1 / Tier-2 / CnC hashes if restarted
    done_hashes: set[str] = set()
    tier1_counts = {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0}
    wave_counts: dict[str, dict[str, int]] = {}
    avg_dom_min, avg_dom_max = 99.0, 0.0
    if FA_TIER1_LOG.exists():
        for line in FA_TIER1_LOG.read_text(encoding="utf-8", errors="replace").splitlines():
            if not line.strip():
                continue
            try:
                r = json.loads(line)
                done_hashes.add(r["dom_hash"])
                st = r["status"]
                tier1_counts["total"] += 1
                tier1_counts[st] = tier1_counts.get(st, 0) + 1
                w = r.get("wave", "F1")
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
    tier2_done_hashes: set[str] = set()
    if FA_TIER2_LOG.exists():
        for line in FA_TIER2_LOG.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.strip():
                try:
                    r = json.loads(line)
                    tier2_results.append(r)
                    tier2_done_hashes.add(r["dom_hash"])
                except Exception:
                    pass

    print("[FrontF-A] Initializing Z_M^* ancestor pools (N=539 c=1 & N=538 c=0)...", flush=True)
    seen_539_paths: set[str] = set()
    orbits_539: set[bytes] = set()
    all_539, st539 = load_539_c1_ancestors(seen_539_paths, orbits_539)
    core_539 = select_diverse_539_core(all_539, max_core=96)
    core_538, st538 = load_538_c0_ancestors(max_diverse=72)

    seen_dom_hashes = set(done_hashes)
    q_f1, q_f2, q_f3 = build_wave_queues(core_539, core_538, seen_dom_hashes)
    q_live: list[F5Candidate] = []
    rng = random.Random(20261203 + len(done_hashes))

    print(
        f"[FrontF-A] READY! 539_pool={st539} (core={len(core_539)}) | 538_pool={st538} | "
        f"gated queues: F1={len(q_f1)} F2={len(q_f2)} F3={len(q_f3)}",
        flush=True,
    )

    survivors: list[F5Candidate] = []
    batch_processed = 0
    live_ingested_basins = 0
    task_seq = 0
    recent_t1: list[dict[str, Any]] = []

    summary_state: dict[str, Any] = {
        "active_stage": "FA_TIER1_12W_SWEEP",
        "pool_539_stats": st539,
        "pool_538_stats": st538,
        "core_539_count": len(core_539),
        "live_ingested_4f_basins": 0,
        "queues_remaining": {"LIVE": 0, "F1": len(q_f1), "F2": len(q_f2), "F3": len(q_f3)},
        "tier1_counts": tier1_counts,
        "wave_counts": wave_counts,
        "avg_dom_range": [round(avg_dom_min, 4) if avg_dom_min < 90 else None, round(avg_dom_max, 4) if avg_dom_max > 0 else None],
        "survivors_queued": 0,
        "tier2_done": len(tier2_results),
        "tier2_unsat": sum(1 for r in tier2_results if r["status"] == "UNSAT"),
        "tier2_timeout": sum(1 for r in tier2_results if r["status"] == "TIMEOUT"),
        "active_tier2": None,
        "tier2_results": tier2_results[-15:],
        "recent_tier1": [],
        "active_cnc": None,
        "cnc_results": [],
    }
    update_live(summary_state)

    def refresh_live_basins() -> None:
        nonlocal live_ingested_basins
        new_539, _ = load_539_c1_ancestors(seen_539_paths, orbits_539)
        if not new_539:
            return
        for nb in new_539:
            all_539.insert(0, nb)
            core_539.insert(0, nb)
            live_ingested_basins += 1
            injected = 0
            # Inject F1 cross-basin unions pairing brand-new Soft-Melt basin with top disjoint basins
            partners = [b for b in core_539[1:40] if not (nb.conf_nodes & b.conf_nodes)]
            for b in partners[:8]:
                c2 = make_f1_candidate([nb, b], seen_dom_hashes, "F1_LIVE")
                if c2 is not None:
                    q_live.append(c2)
                    injected += 1
            for i in range(min(8, len(partners))):
                for j in range(i + 1, min(12, len(partners))):
                    if partners[i].conf_nodes & partners[j].conf_nodes:
                        continue
                    c3 = make_f1_candidate([nb, partners[i], partners[j]], seen_dom_hashes, "F1_LIVE")
                    if c3 is not None:
                        q_live.append(c3)
                        injected += 1
                    if injected >= 22:
                        break
                if injected >= 22:
                    break
            # Inject F2 unit-multiplier rotations of brand-new basin
            f2_new = make_f2_candidates_for_parent(nb, 539, seen_dom_hashes, max_per_parent=10, wave_label="F2_LIVE", rng=rng)
            q_live.extend(f2_new)
            print(
                f"[FrontF-A][LIVE_INGEST] New c=1 basin {nb.source} pal={nb.best_pal:.4f}(M={nb.best_m}) "
                f"conf={nb.conflicts[0][:3]} -> injected {injected + len(f2_new)} live F5 jobs!",
                flush=True,
            )

    # Priority interleaved pull: LIVE first, then ~55% F1, ~30% F2, ~15% F3 per 20-item cycle
    schedule_cycle = (
        ["F1"] * 11 + ["F2"] * 6 + ["F3"] * 3
    )
    cycle_idx = 0

    def pop_next_candidate() -> F5Candidate | None:
        nonlocal cycle_idx
        if q_live:
            return q_live.pop(0)
        for _ in range(len(schedule_cycle)):
            pref = schedule_cycle[cycle_idx % len(schedule_cycle)]
            cycle_idx += 1
            if pref == "F1" and q_f1:
                return q_f1.pop(0)
            if pref == "F2" and q_f2:
                return q_f2.pop(0)
            if pref == "F3" and q_f3:
                return q_f3.pop(0)
        for q in (q_f1, q_f2, q_f3):
            if q:
                return q.pop(0)
        return None

    # --- MAIN 2-TIER F5 LOOP ---
    last_refresh = time.monotonic()
    while not world_record_found():
        if time.monotonic() - last_refresh >= 45.0:
            refresh_live_basins()
            last_refresh = time.monotonic()

        if not (q_live or q_f1 or q_f2 or q_f3):
            # Flush any remaining Tier-2 survivors before auto-rollover!
            if survivors:
                survivors.sort(key=lambda c: (0 if "LIVE" in c.wave or c.wave == "F1" else 1, abs(c.avg_dom - 2.65)))
                if run_tier2_painless(survivors, cpus, args.tier2_timeout, tier2_results, summary_state):
                    return 0
                survivors.clear()
            break

        summary_state["active_stage"] = "FA_TIER1_12W_SWEEP"
        update_live(summary_state)

        in_flight: dict[Any, F5Candidate] = {}
        trigger_tier2 = False

        with ProcessPoolExecutor(max_workers=cpus) as pool:
            # Fill initial 12 slots
            while len(in_flight) < cpus:
                cand = pop_next_candidate()
                if cand is None:
                    break
                task_seq += 1
                solver = "cadical" if (task_seq % 2 == 1) else "kissat"
                fut = pool.submit(
                    _tier1_solve_worker,
                    {
                        "cid": cand.cid,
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
                        "seed": 10000 + task_seq,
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
                        print(f"[FrontF-A][Tier1] ERROR {cand.cid}: {exc}", flush=True)
                        continue

                    col = res.pop("coloring", None)
                    res["ts"] = time.time()
                    st = res["status"]

                    tier1_counts["total"] += 1
                    tier1_counts[st] = tier1_counts.get(st, 0) + 1
                    wc = wave_counts.setdefault(cand.wave, {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0})
                    wc["total"] += 1
                    wc[st] = wc.get(st, 0) + 1
                    avg_dom_min = min(avg_dom_min, cand.avg_dom)
                    avg_dom_max = max(avg_dom_max, cand.avg_dom)
                    batch_processed += 1

                    if st == "SAT" and col is not None:
                        rec = check_and_record_candidate(col, k=6, source=f"front_fa_tier1_{cand.cid}", meta=res)
                        res["record"] = rec
                        append_log(FA_TIER1_LOG, res)
                        summary_state["active_stage"] = "RECORD_FOUND"
                        summary_state["tier1_counts"] = tier1_counts
                        update_live(summary_state)
                        print(f"[FrontF-A][Tier1] !!! WORLD RECORD SAT HIT !!! {cand.cid} rec={rec}", flush=True)
                        return 0

                    append_log(FA_TIER1_LOG, res)
                    recent_t1.append({
                        "cid": cand.cid, "wave": cand.wave, "avg_dom": cand.avg_dom,
                        "vars": res["num_vars"], "cls": res["num_clauses"],
                        "solver": res["solver"], "status": st, "wall_sec": res["wall_sec"],
                    })
                    recent_t1 = recent_t1[-25:]

                    if st == "TIMEOUT" and cand.dom_hash not in tier2_done_hashes:
                        survivors.append(cand)
                        print(
                            f"[FrontF-A][SURVIVOR #{len(survivors)}] {cand.cid} wave={cand.wave} "
                            f"avg_dom={cand.avg_dom} vars={res['num_vars']} cls={res['num_clauses']} "
                            f"solver={res['solver']} survived {res['wall_sec']}s!",
                            flush=True,
                        )
                    elif tier1_counts["total"] % 10 == 0 or st == "TIMEOUT":
                        print(
                            f"[FrontF-A][Tier1 #{tier1_counts['total']}] {cand.cid} {cand.wave} avg={cand.avg_dom} "
                            f"{res['solver']} -> {st} ({res['wall_sec']}s) | surv={len(survivors)}",
                            flush=True,
                        )

                    # Periodically ingest new 4f Soft-Melt basins
                    if time.monotonic() - last_refresh >= 45.0:
                        refresh_live_basins()
                        last_refresh = time.monotonic()

                    # Check Tier-2 trigger: >= 3 survivors OR end of 100-candidate batch with >= 1 survivor
                    if len(survivors) >= args.survivor_trigger or (batch_processed >= args.batch_size and survivors):
                        trigger_tier2 = True

                    summary_state.update({
                        "live_ingested_4f_basins": live_ingested_basins,
                        "queues_remaining": {"LIVE": len(q_live), "F1": len(q_f1), "F2": len(q_f2), "F3": len(q_f3)},
                        "tier1_counts": tier1_counts,
                        "wave_counts": wave_counts,
                        "avg_dom_range": [round(avg_dom_min, 4), round(avg_dom_max, 4)],
                        "survivors_queued": len(survivors),
                        "recent_tier1": recent_t1[-12:],
                    })
                    update_live(summary_state)

                    # Refill slot ONLY if we are NOT draining for Tier-2!
                    if not trigger_tier2 and not world_record_found():
                        nxt = pop_next_candidate()
                        if nxt is not None:
                            task_seq += 1
                            solver = "cadical" if (task_seq % 2 == 1) else "kissat"
                            nfut = pool.submit(
                                _tier1_solve_worker,
                                {
                                    "cid": nxt.cid,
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
                                    "seed": 10000 + task_seq,
                                },
                            )
                            in_flight[nfut] = nxt

        # Pool cleanly drained (0 Tier-1 workers active -> all 12 cores free for Tier-2 PaInleSS!)
        if trigger_tier2 and survivors and not world_record_found():
            survivors.sort(key=lambda c: (0 if "LIVE" in c.wave or c.wave == "F1" else 1, abs(c.avg_dom - 2.65)))
            take_n = min(len(survivors), 3 if len(survivors) >= args.survivor_trigger else 2)
            batch_survs = survivors[:take_n]
            survivors = survivors[take_n:]
            for s in batch_survs:
                tier2_done_hashes.add(s.dom_hash)
            batch_processed = 0
            summary_state["survivors_queued"] = len(survivors)
            if run_tier2_painless(batch_survs, cpus, args.tier2_timeout, tier2_results, summary_state):
                return 0
        elif batch_processed >= args.batch_size:
            batch_processed = 0

    if world_record_found():
        return 0

    # === AUTO-ROLLOVER: Resume 426v (M=569) & 432v (M=577) Adaptive CnC on 12 cores from logs/cnc_4d/! ===
    print("[FrontF-A] All F5 queues saturated -> AUTO-ROLLOVER to 12w Adaptive CnC (426v M=569 & 432v M=577)!", flush=True)
    done_cnc: set[str] = set()
    cnc_results: list[dict[str, Any]] = []
    if FA_CNC_LOG.exists():
        for line in FA_CNC_LOG.read_text(encoding="utf-8", errors="replace").splitlines():
            if line.strip():
                r = json.loads(line)
                done_cnc.add(r["target"])
                cnc_results.append(r)

    rollover_cnc = [
        ("M569_u76_4x1_2_c1_4",  569,  76, "4x1_2", 4),
        ("M569_u76_4x1_2_c1_0",  569,  76, "4x1_2", 0),
        ("M577_u152_4x1_2_c1_4", 577, 152, "4x1_2", 4),
        ("M577_u152_4x1_2_c1_0", 577, 152, "4x1_2", 0),
    ]
    for tname, M, u, pn, c1 in rollover_cnc:
        if world_record_found():
            return 0
        if tname in done_cnc:
            continue
        meta = build_general_twisted_cnf(539, M, u, S6_CLASSES[pn], use_neg=True, c1_pin=c1)
        if meta.get("trivial_unsat"):
            continue
        print(f"[FrontF-A-Rollover] RESUME/START 12w AdaptiveCnC {tname} vars={meta['num_vars']} cls={meta['num_clauses']}", flush=True)
        res = run_adaptive_cnc(
            target_name=tname,
            num_vars=meta["num_vars"],
            base_clauses=meta["clauses"],
            decode_fn=lambda tv, m=meta: decode_general_twisted(tv, m),
            workers=cpus,
            init_depths=(9, 10, 11, 8, 12),
            init_min_cubes=400,
            init_max_cubes=1200,
            cube_timeout=90.0,
            cube_max_conflicts=1_500_000,
            max_depth=4,
            split_depth=4,
            max_depth_timeout=600.0,
            state_dir=CNC_4D_DIR,
            live_status_path=FA_LIVE,
            extra_meta={"M": M, "u": u, "pi": pn, "c1_pin": c1},
            active_stage_label=f"FA_ROLLOVER_12W_CNC_{tname}",
        )
        res.update({"M": M, "u": u, "pi": pn, "c1_pin": c1, "ts": time.time()})
        if not res.get("resumed_complete"):
            append_log(FA_CNC_LOG, res)
            cnc_results.append(res)
            done_cnc.add(tname)
            update_live({"active_cnc": None, "cnc_results": cnc_results})
        if res["status"] == "SAT":
            return 0

    update_live({"active_stage": "DONE", "active_tier2": None, "active_cnc": None})
    print("[FrontF-A] All F5 waves and 426v/432v CnC rollover completed.", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
