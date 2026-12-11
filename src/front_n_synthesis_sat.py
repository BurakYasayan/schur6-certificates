#!/usr/bin/env python3
"""Front N-A (12 Cores, Phase 4N "BÜYÜK SENTEZ"): 3 Orthogonal SAT Tracks + Anti-Hammering.

Per 24-job Tier-1 batch (12c CaDiCaL 3.1.0, 180s):
  - Track S1 (12/24 = 50%, MAIN WEAPON): Zero-Counter Cross-DNA Bridge SAT (BRIDGE_UNION_SAT)
      NO Sinz cardinality counter! Combines 2-3 distant c=1 parents (6! aligned) into initial
      domains D(x) + 1/2-step conflict neighborhood & random hotspots -> avg_dom in [2.80..4.20].
  - Track S2 (7/24 = 30%, NEW): Sum-Free mod p Residual Slice Freedom SAT (MODP_SLICE_SAT)
      NO Sinz counter! Unlocks ALL integers x mod p in sum-free R (p in {5,7,11,13}) + conflict
      neighbors (~90..170 free nodes), prioritizing untested low-pal (0.55..0.68) seeds!
  - Track S3 (5/24 = 20%): M1_GLOBAL_KFLIP for Neglected Elites (low-pal legacy c=1, fresh 4N c=1,
      ultra-low-pal c=2 <0.58) with FULL historical ZERO_DUPLICATE restore.

Layer-2 (12c PaInleSS, 900s = 15m):
  - Max n_pick = 2 jobs per cycle in S1 -> S2 -> S3 round-robin order.
  - HARD ANTI-HAMMERING: MAX_T2_TIMEOUT_PER_SEED = 1 (any seed_uid or S1 parent tuple that
    receives one 900s TIMEOUT in T2 is permanently barred from T2).
  - Guaranteed try/finally /tmp/f4n_* CNF cleanup on every single T1 and T2 job!
"""
from __future__ import annotations

import argparse
import hashlib
import json
import random
import shutil
import sys
import tempfile
import time
from collections import defaultdict
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Sequence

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
    encode_sinz_atmost,
    find_schur_conflicts,
    load_coloring,
    solve_cnf_file,
)

LOG_DIR = PROJECT_ROOT / "logs" / "phase4n"
LOG_4M_DIR = PROJECT_ROOT / "logs" / "phase4m"

FN_T1_LOG = LOG_DIR / "front_n_a_t1.jsonl"
FN_T2_LOG = LOG_DIR / "front_n_a_t2.jsonl"
FN_RADIUS_LOG = LOG_DIR / "basin_exact_radius_unsat.jsonl"
FN_TUNER_LOG = LOG_DIR / "auto_tuner.jsonl"
FN_LIVE = LOG_DIR / "front_n_a_live.json"
SYNTH_EVENTS_LOG = LOG_DIR / "synthesis_events.jsonl"

K_COLORS = 6
TARGET_N = 539
C2_ELITE_PAL_MAX = 0.58
MAX_T2_TIMEOUT_PER_SEED = 1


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


# =============================================================================
# 1. Exact pal_full, 6! Alignment & Sum-Free Slice Precomputation
# =============================================================================

_PAL_AXES_CACHE: dict[int, list[tuple[int, int, int, int, int, int]]] = {}
_TRIPLES_CACHE: dict[int, list[tuple[int, int, int]]] = {}
_NBRS_CACHE: dict[int, list[list[int]]] = {}


def _get_pal_axes(n: int, m_lo: int = 480, m_hi: int = 1078, min_pairs: int = 150):
    if n in _PAL_AXES_CACHE:
        return _PAL_AXES_CACHE[n]
    axes = []
    for M in range(m_lo, m_hi + 1):
        x_lo = max(1, M - n)
        x_hi = min(n, (M - 1) // 2)
        tot = x_hi - x_lo + 1
        if tot >= min_pairs:
            axes.append((M, x_lo - 1, x_hi, M - x_hi - 1, M - x_lo, tot))
    _PAL_AXES_CACHE[n] = axes
    return axes


def pal_full_single(arr0: np.ndarray) -> tuple[float, int]:
    n = int(arr0.shape[0])
    best_p = -1.0
    best_m = -1
    for M, a0, a1, b0, b1, tot in _get_pal_axes(n):
        r = float((arr0[a0:a1] == arr0[b0:b1][::-1]).sum()) / float(tot)
        if r > best_p:
            best_p = r
            best_m = M
    return (round(best_p, 4) if best_p >= 0 else 0.0), best_m


def _get_schur_triples(n: int) -> list[tuple[int, int, int]]:
    if n not in _TRIPLES_CACHE:
        ts: list[tuple[int, int, int]] = []
        for x in range(1, n // 2 + 1):
            for y in range(x, n - x + 1):
                ts.append((x, y, x + y))
        _TRIPLES_CACHE[n] = ts
    return _TRIPLES_CACHE[n]


def _get_schur_nbrs(n: int) -> list[list[int]]:
    if n not in _NBRS_CACHE:
        adj: list[set[int]] = [set() for _ in range(n + 1)]
        for x, y, z in _get_schur_triples(n):
            if x == y:
                adj[x].add(z)
                adj[z].add(x)
            else:
                adj[x].update((y, z))
                adj[y].update((x, z))
                adj[z].update((x, y))
        _NBRS_CACHE[n] = [sorted(s) for s in adj]
    return _NBRS_CACHE[n]


def exact_aligned_hamming(a0: np.ndarray, b0: np.ndarray) -> int:
    n = int(a0.shape[0])
    idx = a0.astype(np.int32) * 6 + b0.astype(np.int32)
    cnt = np.bincount(idx, minlength=36).reshape(6, 6).tolist()
    dp = [-1] * 64
    dp[0] = 0
    for mask in range(64):
        r = mask.bit_count()
        if r >= 6 or dp[mask] < 0:
            continue
        base = dp[mask]
        row = cnt[r]
        for c in range(6):
            bit = 1 << c
            if not (mask & bit):
                nm = mask | bit
                cand = base + row[c]
                if cand > dp[nm]:
                    dp[nm] = cand
    return n - dp[63]


def exact_align_coloring(a0: np.ndarray, b0: np.ndarray) -> tuple[int, np.ndarray, list[int]]:
    """Return (hamming_dist, aligned_b0, perm_b2a) minimizing Hamming(a0, perm(b0))."""
    n = int(a0.shape[0])
    idx = a0.astype(np.int32) * 6 + b0.astype(np.int32)
    cnt = np.bincount(idx, minlength=36).reshape(6, 6).tolist()
    dp = [-1] * 64
    choice = [-1] * 64
    dp[0] = 0
    for mask in range(64):
        r = mask.bit_count()
        if r >= 6 or dp[mask] < 0:
            continue
        base = dp[mask]
        row = cnt[r]
        for c in range(6):
            bit = 1 << c
            if not (mask & bit):
                nm = mask | bit
                cand = base + row[c]
                if cand > dp[nm]:
                    dp[nm] = cand
                    choice[nm] = c
    perm = [0] * 6
    mask = 63
    for r in range(5, -1, -1):
        c = choice[mask]
        perm[c] = r
        mask ^= 1 << c
    perm_arr = np.asarray(perm, dtype=np.int8)
    return n - dp[63], perm_arr[b0.astype(np.int32)], perm


def _precompute_sum_free_slices() -> list[tuple[int, tuple[int, ...], int]]:
    """Return valid modular slices (p, allowed_R, base_free_cnt_on_539) for p in {5,7,11,13}.

    Includes sum-free subsets R (60..220 free) and modular-anchor complements R = Z_p - F
    with 1-2 fixed modular anchor classes F (320..500 free, right across the CDCL transition!).
    """
    from itertools import combinations
    slices: list[tuple[int, tuple[int, ...], int]] = []
    seen_sig: set[tuple[int, tuple[int, ...]]] = set()
    for p in (5, 7, 11, 13):
        max_r = {5: 2, 7: 2, 11: 4, 13: 4}[p]
        for sz in range(1, max_r + 1):
            for comb in combinations(range(1, p), sz):
                rset = set(comb)
                if all(((a + b) % p) not in rset for a in rset for b in rset):
                    cnt = sum(1 for x in range(1, TARGET_N + 1) if (x % p) in rset)
                    if 60 <= cnt <= 220:
                        sig = (p, tuple(comb))
                        if sig not in seen_sig:
                            seen_sig.add(sig)
                            slices.append((p, tuple(comb), cnt))
        # Complement slices: lock 1 or 2 residue classes mod p as anchor skeleton, free rest!
        max_anchor = 2 if p >= 7 else 1
        for fsz in range(1, max_anchor + 1):
            for fixed_comb in combinations(range(p), fsz):
                fset = set(fixed_comb)
                r_comp = tuple(r for r in range(p) if r not in fset)
                cnt = sum(1 for x in range(1, TARGET_N + 1) if (x % p) not in fset)
                if 320 <= cnt <= 505:
                    sig = (p, r_comp)
                    if sig not in seen_sig:
                        seen_sig.add(sig)
                        slices.append((p, r_comp, cnt))
    return slices


SUM_FREE_SLICES = _precompute_sum_free_slices()


# =============================================================================
# 2. Exact Zero-Counter Restricted-Domain CNF (S1 Bridge & S2 Mod-p Slice)
#    + Zero-Proxy Global K-Flip CNF (S3)
# =============================================================================

_BASE_SCHUR_STR_CACHE: dict[int, tuple[str, int]] = {}


def _get_base_schur_cnf_str(n: int) -> tuple[str, int]:
    if n in _BASE_SCHUR_STR_CACHE:
        return _BASE_SCHUR_STR_CACHE[n]
    lines: list[str] = []
    for i in range(1, n + 1):
        base = (i - 1) * K_COLORS
        vs = [base + c + 1 for c in range(K_COLORS)]
        lines.append(f"{vs[0]} {vs[1]} {vs[2]} {vs[3]} {vs[4]} {vs[5]} 0\n")
        for c1 in range(K_COLORS):
            v1 = -vs[c1]
            for c2 in range(c1 + 1, K_COLORS):
                lines.append(f"{v1} {-vs[c2]} 0\n")
    for x, y, z in _get_schur_triples(n):
        bx = (x - 1) * K_COLORS
        bz = (z - 1) * K_COLORS
        if x == y:
            for c in range(K_COLORS):
                lines.append(f"{-(bx + c + 1)} {-(bz + c + 1)} 0\n")
        else:
            by = (y - 1) * K_COLORS
            for c in range(K_COLORS):
                lines.append(f"{-(bx + c + 1)} {-(by + c + 1)} {-(bz + c + 1)} 0\n")
    joined = "".join(lines)
    cnt = len(lines)
    _BASE_SCHUR_STR_CACHE[n] = (joined, cnt)
    return joined, cnt


def write_domain_schur_cnf(
    cnf_path: Path,
    n: int,
    domains: list[list[int]],
) -> tuple[int, int, dict[int, dict[int, int]], dict[int, int], bool]:
    """Write zero-counter pure 6-color Schur CNF over node domains (list of allowed 0..5 lists).

    Returns (num_vars, num_clauses, var_map, fixed_col, trivial_unsat).
    """
    var_map: dict[int, dict[int, int]] = {}
    fixed_col: dict[int, int] = {}
    dom_sets: list[set[int]] = [set() for _ in range(n + 1)]
    next_var = 0
    lines: list[str] = []

    for x in range(1, n + 1):
        ds = sorted(set(int(c) for c in domains[x - 1]))
        if not ds:
            return 0, 1, {}, {}, True
        dom_sets[x] = set(ds)
        if len(ds) == 1:
            fixed_col[x] = ds[0]
        else:
            vm: dict[int, int] = {}
            vs: list[int] = []
            for c in ds:
                next_var += 1
                vm[c] = next_var
                vs.append(next_var)
            var_map[x] = vm
            lines.append(" ".join(str(v) for v in vs) + " 0\n")
            for i in range(len(vs)):
                v1 = -vs[i]
                for j in range(i + 1, len(vs)):
                    lines.append(f"{v1} {-vs[j]} 0\n")

    seen_cl: set[tuple[int, ...]] = set()
    for x, y, z in _get_schur_triples(n):
        fx = fixed_col.get(x)
        fz = fixed_col.get(z)
        if x == y:
            if fx is not None and fz is not None:
                if fx == fz:
                    return next_var, 1, var_map, fixed_col, True
                continue
            if fx is not None:
                if fx in dom_sets[z]:
                    cl = (-var_map[z][fx],)
                    if cl not in seen_cl:
                        seen_cl.add(cl)
                        lines.append(f"{cl[0]} 0\n")
                continue
            if fz is not None:
                if fz in dom_sets[x]:
                    cl = (-var_map[x][fz],)
                    if cl not in seen_cl:
                        seen_cl.add(cl)
                        lines.append(f"{cl[0]} 0\n")
                continue
            for c in dom_sets[x] & dom_sets[z]:
                vx, vz = var_map[x][c], var_map[z][c]
                cl = (-vx, -vz) if vx < vz else (-vz, -vx)
                if cl not in seen_cl:
                    seen_cl.add(cl)
                    lines.append(f"{cl[0]} {cl[1]} 0\n")
        else:
            fy = fixed_col.get(y)
            fvals = [fc for fc in (fx, fy, fz) if fc is not None]
            nf = len(fvals)
            if nf == 3:
                if fx == fy == fz:
                    return next_var, 1, var_map, fixed_col, True
                continue
            if nf == 2:
                if fvals[0] != fvals[1]:
                    continue
                c = fvals[0]
                u = x if fx is None else (y if fy is None else z)
                if c in dom_sets[u]:
                    cl = (-var_map[u][c],)
                    if cl not in seen_cl:
                        seen_cl.add(cl)
                        lines.append(f"{cl[0]} 0\n")
                continue
            if nf == 1:
                c = fvals[0]
                free_pair = [pos for pos, fc in ((x, fx), (y, fy), (z, fz)) if fc is None]
                u, w = free_pair[0], free_pair[1]
                if c in dom_sets[u] and c in dom_sets[w]:
                    vu, vw = var_map[u][c], var_map[w][c]
                    cl = (-vu, -vw) if vu < vw else (-vw, -vu)
                    if cl not in seen_cl:
                        seen_cl.add(cl)
                        lines.append(f"{cl[0]} {cl[1]} 0\n")
                continue
            common = dom_sets[x] & dom_sets[y] & dom_sets[z]
            for c in common:
                vx, vy, vz = var_map[x][c], var_map[y][c], var_map[z][c]
                lines.append(f"{-vx} {-vy} {-vz} 0\n")

    n_clauses = len(lines)
    with cnf_path.open("w", encoding="utf-8") as fh:
        fh.write(f"p cnf {max(1, next_var)} {n_clauses}\n")
        fh.writelines(lines)
    return next_var, n_clauses, var_map, fixed_col, False


def decode_domain_coloring(
    true_vars: set[int],
    n: int,
    var_map: dict[int, dict[int, int]],
    fixed_col: dict[int, int],
) -> list[int] | None:
    col: list[int] = []
    for x in range(1, n + 1):
        if x in fixed_col:
            col.append(fixed_col[x] + 1)
        else:
            picked = 0
            for c, vid in var_map[x].items():
                if vid in true_vars:
                    picked = c + 1
                    break
            if picked == 0:
                return None
            col.append(picked)
    return col


def write_kflip_cnf(
    cnf_path: Path,
    arr0: np.ndarray,
    k_budget: int,
    conflict_nodes_first: Sequence[int] | None = None,
) -> tuple[int, int]:
    n = int(arr0.shape[0])
    base_str, base_clauses = _get_base_schur_cnf_str(n)
    front = [v for v in (conflict_nodes_first or []) if 1 <= v <= n]
    front_set = set(front)
    rest = [i for i in range(1, n + 1) if i not in front_set]
    counted_nodes = front + rest
    flip_lits = [-((i - 1) * K_COLORS + int(arr0[i - 1]) + 1) for i in counted_nodes]
    next_var = n * K_COLORS

    def alloc_var() -> int:
        nonlocal next_var
        next_var += 1
        return next_var

    sinz_clauses = encode_sinz_atmost(flip_lits, int(k_budget), alloc_var)
    total_clauses = base_clauses + len(sinz_clauses)
    sinz_str = "".join(" ".join(str(x) for x in cl) + " 0\n" for cl in sinz_clauses)
    with cnf_path.open("w", encoding="utf-8") as fh:
        fh.write(f"p cnf {next_var} {total_clauses}\n")
        fh.write(base_str)
        fh.write(sinz_str)
    return next_var, total_clauses


def decode_kflip_coloring(true_vars: set[int], n: int) -> list[int] | None:
    col: list[int] = []
    for i in range(1, n + 1):
        base = (i - 1) * K_COLORS
        picked = 0
        for c in range(K_COLORS):
            if (base + c + 1) in true_vars:
                picked = c + 1
                break
        if picked == 0:
            return None
        col.append(picked)
    return col


# =============================================================================
# 3. Unified Seed & History Indexer (Legacy 8,267 + DN 378+ + Live 4N)
# =============================================================================

@dataclass
class NSeed:
    uid: str
    origin: str  # "LEGACY_C1" | "DN_C1" | "SYNTH4N_C1" | "ELITE_C2"
    arr0: np.ndarray
    n: int
    conflicts: list[tuple[int, int, int, int]]
    pal_full: float
    best_m_full: int
    prior_m1_runs: int = 0

    @property
    def n_conflicts(self) -> int:
        return len(self.conflicts)


class SynthesisPoolManager:
    """Loads ALL 8,267 legacy c=1, all DN c=1, elite c=2 (<0.58), and live-polls Phase 4N discoveries."""

    def __init__(self, prior_t1_counts: dict[str, int]) -> None:
        self.prior_t1_counts = prior_t1_counts
        self.legacy_c1: list[NSeed] = []          # sorted by pal_full ascending
        self.legacy_low_pal: list[NSeed] = []     # pal_full < 0.68 first, or lowest 1500
        self.dn_c1: dict[str, NSeed] = {}
        self.synth4n_c1: dict[str, NSeed] = {}
        self.elite_c2: dict[str, NSeed] = {}
        self.seen_files: set[str] = set()
        self.c2_pal_cache: dict[str, float] = {}

    def load_initial(self) -> None:
        t0 = time.monotonic()
        # Pre-seed pal_full cache from Phase 4M denovo_events + Phase 4N synthesis_events
        for ev_log in (LOG_4M_DIR / "denovo_events.jsonl", SYNTH_EVENTS_LOG):
            for ev in read_jsonl(ev_log):
                fp = ev.get("file", "")
                if fp and "pal_full" in ev:
                    self.c2_pal_cache[Path(fp).name] = float(ev["pal_full"])

        # 1. Legacy c1_n539_*.txt (EXCLUDING c1_n539_4n_*)
        leg_rows: list[list[int]] = []
        leg_paths: list[Path] = []
        for p in sorted(CHECKPOINTS_DIR.glob("c1_n539_*.txt")):
            if p.name.startswith("c1_n539_4n_"):
                continue
            try:
                toks = p.read_text(encoding="utf-8").split()
                if len(toks) == TARGET_N:
                    leg_rows.append([int(x) - 1 for x in toks])
                    leg_paths.append(p)
                    self.seen_files.add(p.name)
            except Exception:
                continue

        if leg_rows:
            A = np.array(leg_rows, dtype=np.int8)
            K = A.shape[0]
            bp = np.full(K, -1.0, dtype=np.float64)
            bm = np.full(K, -1, dtype=np.int32)
            for M, a0, a1, b0, b1, tot in _get_pal_axes(TARGET_N):
                eq = (A[:, a0:a1] == A[:, b0:b1][:, ::-1]).sum(axis=1) / float(tot)
                mask = eq > bp
                bp[mask] = eq[mask]
                bm[mask] = M
            order = np.argsort(bp).tolist()
            # Keep ALL legacy c=1 (needed for cross-DNA, S2, S3 neglected elites);
            # find_schur_conflicts on demand or all? Fast in vectorized way or on-load: ~8,267 takes ~1.8s.
            for idx in order:
                p = leg_paths[idx]
                arr0 = A[idx]
                confs = find_schur_conflicts((arr0 + 1).tolist())
                if len(confs) != 1:
                    continue
                pf = round(float(bp[idx]), 4)
                uid = p.stem
                sd = NSeed(
                    uid=uid, origin="LEGACY_C1", arr0=arr0.copy(), n=TARGET_N,
                    conflicts=confs, pal_full=pf, best_m_full=int(bm[idx]),
                    prior_m1_runs=self.prior_t1_counts.get(uid, 0),
                )
                self.legacy_c1.append(sd)
                if pf < 0.68 or len(self.legacy_low_pal) < 1200:
                    self.legacy_low_pal.append(sd)

        self.poll_dynamic()
        print(
            f"[FrontN-A] Pools loaded ({time.monotonic()-t0:.2f}s): legacy={len(self.legacy_c1)} "
            f"(low_pal={len(self.legacy_low_pal)}), dn_c1={len(self.dn_c1)}, "
            f"4n_c1={len(self.synth4n_c1)}, elite_c2(<0.58)={len(self.elite_c2)}",
            flush=True,
        )

    def poll_dynamic(self) -> tuple[int, int]:
        new_c1 = new_c2 = 0
        # Poll new 4N c=1, old DN c=1, 4N c=2 (<0.58), and DN c=2 (<0.58)
        globs_c1 = [
            ("SYNTH4N_C1", "c1_n539_4n_*.txt"),
            ("DN_C1", "dn_n539_c1_4m_*.txt"),
        ]
        for origin, pat in globs_c1:
            for p in sorted(CHECKPOINTS_DIR.glob(pat), key=lambda x: x.stat().st_mtime, reverse=True):
                if p.name in self.seen_files:
                    continue
                self.seen_files.add(p.name)
                try:
                    col1, _ = load_coloring(p, max_colors=6, expected_n=TARGET_N)
                except Exception:
                    continue
                confs = find_schur_conflicts(col1)
                if len(confs) == 0:
                    check_and_record_candidate(col1, k=6, source="front_n_poll_catch", meta={"file": str(p)})
                    continue
                if len(confs) != 1:
                    continue
                arr0 = np.asarray(col1, dtype=np.int8) - 1
                pf, bm = pal_full_single(arr0)
                uid = p.stem
                sd = NSeed(
                    uid=uid, origin=origin, arr0=arr0, n=TARGET_N, conflicts=confs,
                    pal_full=pf, best_m_full=bm, prior_m1_runs=self.prior_t1_counts.get(uid, 0),
                )
                if origin == "SYNTH4N_C1":
                    self.synth4n_c1[uid] = sd
                else:
                    self.dn_c1[uid] = sd
                new_c1 += 1

        for pat in ("c2_n539_4n_*.txt", "dn_n539_c2_4m_*.txt"):
            for p in sorted(CHECKPOINTS_DIR.glob(pat), key=lambda x: x.stat().st_mtime, reverse=True):
                if p.name in self.seen_files:
                    continue
                self.seen_files.add(p.name)
                kp = self.c2_pal_cache.get(p.name)
                if kp is not None and kp >= C2_ELITE_PAL_MAX:
                    continue
                try:
                    col1, _ = load_coloring(p, max_colors=6, expected_n=TARGET_N)
                except Exception:
                    continue
                confs = find_schur_conflicts(col1)
                if len(confs) == 0:
                    check_and_record_candidate(col1, k=6, source="front_n_poll_catch", meta={"file": str(p)})
                    continue
                arr0 = np.asarray(col1, dtype=np.int8) - 1
                pf, bm = pal_full_single(arr0)
                self.c2_pal_cache[p.name] = pf
                if len(confs) == 1:
                    uid = p.stem
                    sd = NSeed(
                        uid=uid, origin="SYNTH4N_C1" if "_4n_" in p.name else "DN_C1",
                        arr0=arr0, n=TARGET_N, conflicts=confs, pal_full=pf, best_m_full=bm,
                    )
                    if "_4n_" in p.name:
                        self.synth4n_c1[uid] = sd
                    else:
                        self.dn_c1[uid] = sd
                    new_c1 += 1
                elif len(confs) == 2 and pf < C2_ELITE_PAL_MAX:
                    uid = p.stem
                    self.elite_c2[uid] = NSeed(
                        uid=uid, origin="ELITE_C2", arr0=arr0, n=TARGET_N, conflicts=confs,
                        pal_full=pf, best_m_full=bm, prior_m1_runs=self.prior_t1_counts.get(uid, 0),
                    )
                    new_c2 += 1
        return new_c1, new_c2


# =============================================================================
# 4. Track Builders & Workers (T1 12c CaDiCaL 180s -> T2 12c PaInleSS 900s)
# =============================================================================

@dataclass
class NJob:
    cid: str
    track: str              # "S1_BRIDGE" | "S2_MODP" | "S3_KFLIP"
    anti_key: str           # parent_pair key for S1, seed_uid for S2/S3
    seed_uid: str           # primary uid or bridge uid
    n: int
    n_conflicts: int
    pal_full: float
    meta: dict[str, Any] = field(default_factory=dict)
    domains: list[list[int]] | None = None    # for S1 & S2
    arr0_list: list[int] | None = None        # for S3
    conflicts: list[tuple[int, int, int, int]] = field(default_factory=list)
    k_budget: int = 0                         # for S3
    seed_int: int = 1
    timeout_sec: float = 180.0

    def t2_priority_key(self) -> tuple[float, int]:
        # Favor lower pal_full and (for S1) higher avg_dom / fresh bridge
        return (self.pal_full, -int(self.meta.get("w_free", self.k_budget)))


def _t1_worker(payload: dict[str, Any]) -> dict[str, Any]:
    t0 = time.monotonic()
    track = payload["track"]
    n = int(payload["n"])
    td = tempfile.mkdtemp(prefix="f4n_t1_")
    n_vars = n_clauses = 0
    res: dict[str, Any] = {"status": "ERROR"}
    var_map: dict[int, dict[int, int]] = {}
    fixed_col: dict[int, int] = {}
    triv_unsat = False
    arr0 = None

    try:
        cnf_path = Path(td) / "task.cnf"
        if track in ("S1_BRIDGE", "S2_MODP"):
            n_vars, n_clauses, var_map, fixed_col, triv_unsat = write_domain_schur_cnf(
                cnf_path, n, payload["domains"]
            )
        else:
            arr0 = np.asarray(payload["arr0_list"], dtype=np.int8)
            confs = [tuple(x) for x in payload["conflicts"]]
            conf_nodes = sorted({v for a, b, z, _ in confs for v in (a, b, z) if 1 <= v <= n})
            n_vars, n_clauses = write_kflip_cnf(
                cnf_path, arr0, k_budget=int(payload["k_budget"]), conflict_nodes_first=conf_nodes
            )

        if triv_unsat:
            res = {"status": "UNSAT", "conflicts": 0, "decisions": 0, "true_vars": set()}
        else:
            res = solve_cnf_file(
                cnf_path,
                solver="cadical",
                timeout_sec=float(payload["timeout_sec"]),
                seed=int(payload["seed_int"]),
            )
    finally:
        shutil.rmtree(td, ignore_errors=True)

    wall = round(time.monotonic() - t0, 3)
    status = res.get("status", "ERROR")
    coloring = None
    if status == "SAT" and res.get("true_vars"):
        if track in ("S1_BRIDGE", "S2_MODP"):
            coloring = decode_domain_coloring(res["true_vars"], n, var_map, fixed_col)
        else:
            coloring = decode_kflip_coloring(res["true_vars"], n)

    out = {
        "cid": payload["cid"],
        "track": track,
        "anti_key": payload["anti_key"],
        "seed_uid": payload["seed_uid"],
        "n": n,
        "n_conflicts": payload["n_conflicts"],
        "pal_full": payload["pal_full"],
        "k_budget": payload.get("k_budget", 0),
        "num_vars": n_vars,
        "num_clauses": n_clauses,
        "solver": "cadical",
        "status": status,
        "conflicts": res.get("conflicts") or 0,
        "decisions": res.get("decisions") or 0,
        "wall_sec": wall,
        "coloring": coloring,
        "ts": time.time(),
    }
    out.update(payload.get("meta", {}))
    return out


def run_t2_painless(job: NJob, cpus: int = 12, timeout_sec: float = 900.0) -> dict[str, Any]:
    t0 = time.monotonic()
    n = job.n
    td = tempfile.mkdtemp(prefix="f4n_t2_")
    n_vars = n_clauses = 0
    res: dict[str, Any] = {"status": "TIMEOUT"}
    var_map: dict[int, dict[int, int]] = {}
    fixed_col: dict[int, int] = {}
    triv_unsat = False

    try:
        cnf_path = Path(td) / "task_t2.cnf"
        if job.track in ("S1_BRIDGE", "S2_MODP"):
            assert job.domains is not None
            n_vars, n_clauses, var_map, fixed_col, triv_unsat = write_domain_schur_cnf(
                cnf_path, n, job.domains
            )
        else:
            assert job.arr0_list is not None
            arr0 = np.asarray(job.arr0_list, dtype=np.int8)
            conf_nodes = sorted({v for a, b, z, _ in job.conflicts for v in (a, b, z) if 1 <= v <= n})
            n_vars, n_clauses = write_kflip_cnf(
                cnf_path, arr0, k_budget=job.k_budget, conflict_nodes_first=conf_nodes
            )
        if triv_unsat:
            res = {"status": "UNSAT", "true_vars": set()}
        else:
            res = solve_cnf_painless(cnf_path, cpus=cpus, timeout_sec=timeout_sec, solver_mix="cl")
    finally:
        shutil.rmtree(td, ignore_errors=True)

    wall = round(time.monotonic() - t0, 3)
    status = res.get("status", "TIMEOUT")
    coloring = None
    if status == "SAT" and res.get("true_vars"):
        if job.track in ("S1_BRIDGE", "S2_MODP"):
            coloring = decode_domain_coloring(res["true_vars"], n, var_map, fixed_col)
        else:
            coloring = decode_kflip_coloring(res["true_vars"], n)

    out = {
        "cid": job.cid,
        "track": job.track,
        "anti_key": job.anti_key,
        "seed_uid": job.seed_uid,
        "n": n,
        "n_conflicts": job.n_conflicts,
        "pal_full": job.pal_full,
        "k_budget": job.k_budget,
        "num_vars": n_vars,
        "num_clauses": n_clauses,
        "cpus": cpus,
        "mix": "cl",
        "timeout_sec": timeout_sec,
        "status": status,
        "wall_sec": wall,
        "coloring": coloring,
        "ts": time.time(),
    }
    out.update(job.meta)
    return out


# =============================================================================
# 5. Track Domain Builders (S1 Bridge & S2 Mod-p Slice)
# =============================================================================

def _protect_fixed_triples(n: int, domains: list[set[int]], rng: random.Random) -> None:
    """Guarantee zero fixed monochromatic Schur triples by promoting a node when needed."""
    for x, y, z in _get_schur_triples(n):
        dx, dy, dz = domains[x - 1], domains[y - 1], domains[z - 1]
        if len(dx) == 1 and len(dy) == 1 and len(dz) == 1:
            cx = next(iter(dx))
            if cx == next(iter(dy)) == next(iter(dz)):
                pick = rng.choice((x, y, z))
                domains[pick - 1] = {0, 1, 2, 3, 4, 5}


def build_s1_bridge_domains(
    parents: list[NSeed],
    target_avg_dom: float,
    rng: random.Random,
) -> tuple[list[list[int]], float, int]:
    """Align parents onto parents[0], merge domains, open 1/2-step conflict cone + hot nodes."""
    n = parents[0].n
    doms: list[set[int]] = [{int(c)} for c in parents[0].arr0.tolist()]
    for p in parents[1:]:
        _, aligned, _ = exact_align_coloring(parents[0].arr0, p.arr0)
        for i in range(n):
            doms[i].add(int(aligned[i]))

    # Conflict core + 1-step & 2-step Schur neighborhood
    core = {v for p in parents for a, b, z, _ in p.conflicts for v in (a, b, z) if 1 <= v <= n}
    nbrs = _get_schur_nbrs(n)
    step1: list[int] = sorted({u for v in core for u in nbrs[v] if u not in core})
    rng.shuffle(step1)
    step2_set = {w for u in step1[:60] for w in nbrs[u] if w not in core}
    step2 = list(step2_set)
    rng.shuffle(step2)

    hot_full = 0
    for v in core:
        if len(doms[v - 1]) < 6:
            doms[v - 1] = {0, 1, 2, 3, 4, 5}
            hot_full += 1

    # Guarantee fixed skeleton consistency before quota expansion
    _protect_fixed_triples(n, doms, rng)

    cur_sum = sum(len(s) for s in doms)
    target_sum = target_avg_dom * float(n)

    rest_nodes = [v for v in range(1, n + 1) if v not in core]
    rng.shuffle(rest_nodes)
    expand_order = step1 + step2 + rest_nodes
    seen_exp = set(core)
    for v in expand_order:
        if cur_sum >= target_sum:
            break
        if v in seen_exp:
            continue
        seen_exp.add(v)
        old_len = len(doms[v - 1])
        if old_len < 6:
            doms[v - 1] = {0, 1, 2, 3, 4, 5}
            cur_sum += 6 - old_len
            hot_full += 1

    avg_dom = round(float(cur_sum) / float(n), 3)
    return [sorted(s) for s in doms], avg_dom, hot_full


def build_s2_modp_domains(
    seed: NSeed,
    target_w_free: int,
    rng: random.Random,
) -> tuple[list[list[int]], int, tuple[int, ...], int]:
    """Build zero-counter sum-free mod p slice freedom domains centered around target_w_free."""
    n = seed.n
    arr0 = seed.arr0
    doms: list[set[int]] = [{int(arr0[i])} for i in range(n)]

    conf_verts = {v for a, b, z, _ in seed.conflicts for v in (a, b, z) if 1 <= v <= n}
    base_target = max(45, target_w_free - len(conf_verts))
    # Pick closest modular slice (sum-free or anchor-complement) with gentle variety noise
    cands = sorted(SUM_FREE_SLICES, key=lambda x: (abs(x[2] - base_target) + rng.randint(0, 12)))
    top = cands[: min(8, len(cands))]
    p, R, _ = rng.choice(top)
    rset = set(R)

    free_set = set(conf_verts)
    for x in range(1, n + 1):
        if (x % p) in rset:
            free_set.add(x)

    # Top up with 1-step conflict neighbors up to target_w_free if slightly short
    if len(free_set) < target_w_free:
        nbrs = _get_schur_nbrs(n)
        pool = sorted({u for v in conf_verts for u in nbrs[v] if u not in free_set})
        rng.shuffle(pool)
        for u in pool:
            if len(free_set) >= target_w_free:
                break
            free_set.add(u)
        if len(free_set) < target_w_free:
            others = [x for x in range(1, n + 1) if x not in free_set]
            rng.shuffle(others)
            for u in others[: target_w_free - len(free_set)]:
                free_set.add(u)

    for x in free_set:
        doms[x - 1] = {0, 1, 2, 3, 4, 5}
    _protect_fixed_triples(n, doms, rng)
    actual_free = sum(1 for s in doms if len(s) == 6)
    return [sorted(s) for s in doms], p, R, actual_free


# =============================================================================
# 6. Mandatory 3-Track Selftest (S1 + S2 + S3 + Anti-Hammering + /tmp=0)
# =============================================================================

def run_selftest() -> int:
    t0 = time.monotonic()
    tmp_before = {p.name for p in Path("/tmp").glob("f4n_*")}
    s538_col1, _ = load_coloring(PROJECT_ROOT / "seeds" / "s6_538.txt", max_colors=6, expected_n=538)
    s538_arr = np.asarray(s538_col1, dtype=np.int8) - 1

    # Make two distinct c=1 N=538 defects -> test S1 Bridge & S2 Mod-p & S3 K-flip repair + double-verify!
    defects: list[tuple[np.ndarray, list[tuple[int, int, int, int]]]] = []
    for x in range(220, 320):
        orig = int(s538_arr[x - 1])
        for ca in range(6):
            if ca == orig:
                continue
            tmp = s538_arr.copy()
            tmp[x - 1] = ca
            cs = find_schur_conflicts((tmp + 1).tolist())
            if len(cs) == 1:
                defects.append((tmp, cs))
                break
        if len(defects) >= 2:
            break
    assert len(defects) == 2

    rng = random.Random(4142026)

    # Check exact_align_coloring invariant on two distinct permutations
    perm_test = np.array([2, 0, 5, 1, 4, 3], dtype=np.int8)
    perm_b = perm_test[defects[1][0].astype(np.int32)]
    h_al, al_b, _ = exact_align_coloring(defects[0][0], perm_b)
    assert h_al <= 2 and int((defects[0][0] != al_b).sum()) == h_al

    def verify_538(coloring: list[int], tag: str) -> None:
        td = tempfile.mkdtemp(prefix="f4n_vfy_")
        try:
            vf = Path(td) / "v.txt"
            vf.write_text(" ".join(str(c) for c in coloring) + "\n", encoding="utf-8")
            dv = double_verify(vf, expected_n=538, max_colors=6, count_all=True)
            assert dv.get("ok"), f"{tag} double_verify failed: {dv}"
        finally:
            shutil.rmtree(td, ignore_errors=True)

    # 1. Track S1 Selftest (Zero-counter bridge repair on N=538)
    p1 = NSeed("st_p1", "DN_C1", defects[0][0], 538, defects[0][1], 0.0, -1)
    p2 = NSeed("st_p2", "LEGACY_C1", perm_b, 538, find_schur_conflicts((perm_b + 1).tolist()), 0.0, -1)
    dom_s1, avg_d, hot_f = build_s1_bridge_domains([p1, p2], target_avg_dom=2.2, rng=rng)
    r_s1 = _t1_worker({
        "cid": "ST4N_S1", "track": "S1_BRIDGE", "anti_key": "st_p1|st_p2", "seed_uid": "st_s1",
        "n": 538, "n_conflicts": 1, "pal_full": 0.0, "meta": {"avg_dom": avg_d, "hot_full": hot_f},
        "domains": dom_s1, "seed_int": 101, "timeout_sec": 10.0,
    })
    assert r_s1["status"] == "SAT" and r_s1["coloring"] is not None
    verify_538(r_s1["coloring"], "S1_BRIDGE")

    # 2. Track S2 Selftest (Zero-counter mod p slice repair on N=538)
    dom_s2, p_used, R_used, w_free = build_s2_modp_domains(p1, target_w_free=90, rng=rng)
    r_s2 = _t1_worker({
        "cid": "ST4N_S2", "track": "S2_MODP", "anti_key": "st_p1", "seed_uid": "st_p1",
        "n": 538, "n_conflicts": 1, "pal_full": 0.0,
        "meta": {"mod_p": p_used, "res_slice": list(R_used), "w_free": w_free},
        "domains": dom_s2, "seed_int": 202, "timeout_sec": 10.0,
    })
    assert r_s2["status"] == "SAT" and r_s2["coloring"] is not None
    verify_538(r_s2["coloring"], "S2_MODP")

    # 3. Track S3 Selftest (M1_GLOBAL_KFLIP K=20 repair on N=538)
    r_s3 = _t1_worker({
        "cid": "ST4N_S3", "track": "S3_KFLIP", "anti_key": "st_p1", "seed_uid": "st_p1",
        "n": 538, "n_conflicts": 1, "pal_full": 0.0, "k_budget": 20, "meta": {},
        "arr0_list": p1.arr0.tolist(), "conflicts": p1.conflicts, "seed_int": 303, "timeout_sec": 10.0,
    })
    assert r_s3["status"] == "SAT" and r_s3["coloring"] is not None
    verify_538(r_s3["coloring"], "S3_KFLIP")

    # 4. Also test impossible domain -> UNSAT cleanly + tmp_leftover == 0
    bad_dom = [[0]] * 538
    r_u = _t1_worker({
        "cid": "ST4N_U", "track": "S1_BRIDGE", "anti_key": "bad", "seed_uid": "bad",
        "n": 538, "n_conflicts": 1, "pal_full": 0.0, "meta": {},
        "domains": bad_dom, "seed_int": 404, "timeout_sec": 5.0,
    })
    assert r_u["status"] == "UNSAT"

    leftover = sorted({p.name for p in Path("/tmp").glob("f4n_*")} - tmp_before)
    assert len(leftover) == 0, f"Leftover /tmp/f4n_* dirs: {leftover}"
    print(
        f"PASS_4N_SAT_SELFTEST wall={time.monotonic()-t0:.2f}s | S1(avg_dom={avg_d})={r_s1['wall_sec']}s SAT | "
        f"S2(mod{p_used} R={list(R_used)} W={w_free})={r_s2['wall_sec']}s SAT | S3(K=20)={r_s3['wall_sec']}s SAT | tmp_leftover=0",
        flush=True,
    )
    return 0


# =============================================================================
# 7. Main 12-Core 3-Track Synthesis SAT Loop + Single-Shot Anti-Hammering T2
# =============================================================================

def main() -> int:
    ap = argparse.ArgumentParser(description="Front N-A (Phase 4N): 3-Track Synthesis SAT + Anti-Hammering T2")
    ap.add_argument("--cpus", type=int, default=12)
    ap.add_argument("--tier1-timeout", type=float, default=180.0)
    ap.add_argument("--tier2-timeout", type=float, default=900.0)
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()

    if args.selftest:
        return run_selftest()

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    cpus = max(2, int(args.cpus))
    rng = random.Random(41420269)

    # 1. Restore ALL historical ZERO_DUPLICATE state (Phase 4M/4M.1 + Phase 4N)
    max_unsat_k: dict[str, int] = {}
    tried_s3_seed_k: set[tuple[str, int]] = set()
    tried_t2_seed_k: set[tuple[str, int]] = set()
    tried_s2_key: set[str] = set()
    tried_s1_key: set[str] = set()
    prior_t1_counts: dict[str, int] = defaultdict(int)
    t2_timeouts_by_key: dict[str, int] = defaultdict(int)

    for rad_log in (LOG_4M_DIR / "basin_exact_radius_unsat.jsonl", FN_RADIUS_LOG):
        for r in read_jsonl(rad_log):
            uid = r.get("seed_uid", "")
            k = int(r.get("k_unsat", 0))
            if uid and k > 0:
                max_unsat_k[uid] = max(max_unsat_k.get(uid, 0), k)

    for old_t1 in read_jsonl(LOG_4M_DIR / "front_m_a_t1.jsonl"):
        uid = old_t1.get("seed_uid", "")
        k = int(old_t1.get("k_budget", 0))
        if uid:
            prior_t1_counts[uid] += 1
        if old_t1.get("wave_group") == "M1_GLOBAL_KFLIP" and uid and k > 0:
            tried_s3_seed_k.add((uid, k))
            if old_t1.get("status") == "UNSAT":
                max_unsat_k[uid] = max(max_unsat_k.get(uid, 0), k)
    for old_t2 in read_jsonl(LOG_4M_DIR / "front_m_a_t2.jsonl"):
        if old_t2.get("wave_group") == "M1_GLOBAL_KFLIP":
            uid = old_t2.get("seed_uid", "")
            k = int(old_t2.get("k_budget", 0))
            if uid and k > 0:
                tried_t2_seed_k.add((uid, k))
                if old_t2.get("status") == "UNSAT":
                    max_unsat_k[uid] = max(max_unsat_k.get(uid, 0), k)

    # Restore 4N session state if restarted cleanly
    prior_t1 = read_jsonl(FN_T1_LOG)
    prior_t2 = read_jsonl(FN_T2_LOG)
    prior_at = read_jsonl(FN_TUNER_LOG)
    for r in prior_t1:
        tr = r.get("track", "")
        uid = r.get("seed_uid", "")
        if uid:
            prior_t1_counts[uid] += 1
        if tr == "S1_BRIDGE" and r.get("bridge_sig"):
            tried_s1_key.add(str(r["bridge_sig"]))
        elif tr == "S2_MODP" and r.get("slice_sig"):
            tried_s2_key.add(str(r["slice_sig"]))
        elif tr == "S3_KFLIP" and uid and int(r.get("k_budget", 0)) > 0:
            k = int(r["k_budget"])
            tried_s3_seed_k.add((uid, k))
            if r.get("status") == "UNSAT":
                max_unsat_k[uid] = max(max_unsat_k.get(uid, 0), k)

    for r in prior_t2:
        tr = r.get("track", "")
        ak = r.get("anti_key", "")
        st = r.get("status", "")
        if st == "TIMEOUT" and ak:
            t2_timeouts_by_key[ak] += 1
        if tr == "S3_KFLIP" and r.get("seed_uid") and int(r.get("k_budget", 0)) > 0:
            k = int(r["k_budget"])
            tried_t2_seed_k.add((r["seed_uid"], k))
            if st == "UNSAT":
                max_unsat_k[r["seed_uid"]] = max(max_unsat_k.get(r["seed_uid"], 0), k)

    # Restore Auto-Tuner parameters (calibrated from live phase-transition probes: S1 ~4.35, S2 ~462)
    s1_target_avg_dom = 4.35
    s2_target_w_free = 462
    s3_band = [38, 52]
    for r in prior_at:
        tr = r.get("track", "")
        if r.get("cal") != 2:
            continue
        if tr == "S1_BRIDGE" and "new_val" in r:
            s1_target_avg_dom = float(r["new_val"])
        elif tr == "S2_MODP" and "new_val" in r:
            s2_target_w_free = int(r["new_val"])
        elif tr == "S3_KFLIP" and "new_band" in r:
            s3_band = list(r["new_band"])

    # 2. Load unified pools
    pools = SynthesisPoolManager(prior_t1_counts)
    pools.load_initial()

    # Round-robin queues for T2 (S1 -> S2 -> S3)
    t2_queues: dict[str, dict[str, NJob]] = {"S1_BRIDGE": {}, "S2_MODP": {}, "S3_KFLIP": {}}
    rr_order = ["S1_BRIDGE", "S2_MODP", "S3_KFLIP"]

    track_t1_counts = {
        tr: {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0}
        for tr in ("S1_BRIDGE", "S2_MODP", "S3_KFLIP")
    }
    track_t2_counts = {
        tr: {"total": 0, "UNSAT": 0, "TIMEOUT": 0, "SAT": 0}
        for tr in ("S1_BRIDGE", "S2_MODP", "S3_KFLIP")
    }
    for r in prior_t1:
        tr, st = r.get("track", ""), r.get("status", "")
        if tr in track_t1_counts and st in ("UNSAT", "TIMEOUT", "SAT"):
            track_t1_counts[tr]["total"] += 1
            track_t1_counts[tr][st] += 1
    for r in prior_t2:
        tr, st = r.get("track", ""), r.get("status", "")
        if tr in track_t2_counts and st in ("UNSAT", "TIMEOUT", "SAT"):
            track_t2_counts[tr]["total"] += 1
            track_t2_counts[tr][st] += 1

    t1_done = len(prior_t1)
    t2_done = len(prior_t2)
    dup_blocked_cnt = 0
    anti_hammer_blocked_cnt = 0
    job_seq = t1_done
    batch_cycle = 0
    tuner_wins: dict[str, list[str]] = {"S1_BRIDGE": [], "S2_MODP": [], "S3_KFLIP": []}
    recent_t1: list[dict[str, Any]] = []
    recent_t2: list[dict[str, Any]] = prior_t2[-12:]

    def publish_live(stage: str, active_t2: dict[str, Any] | None) -> None:
        max_to = max(t2_timeouts_by_key.values()) if t2_timeouts_by_key else 0
        payload = {
            "version": "4N",
            "active_stage": stage,
            "batch_cycle": batch_cycle,
            "anti_hammer_limit": MAX_T2_TIMEOUT_PER_SEED,
            "max_t2_timeout_per_seed": max_to,
            "anti_hammer_blocked": anti_hammer_blocked_cnt,
            "dup_blocked": dup_blocked_cnt,
            "tuners": {
                "S1_avg_dom": round(s1_target_avg_dom, 2),
                "S2_w_free": s2_target_w_free,
                "S3_K_band": list(s3_band),
            },
            "pools": {
                "dn_c1": len(pools.dn_c1),
                "synth4n_c1": len(pools.synth4n_c1),
                "legacy_c1": len(pools.legacy_c1),
                "legacy_low_pal": len(pools.legacy_low_pal),
                "elite_c2": len(pools.elite_c2),
            },
            "t1_counts": track_t1_counts,
            "t1_total": t1_done,
            "t2_counts": track_t2_counts,
            "t2_total": t2_done,
            "t2_queue_sizes": {tr: len(q) for tr, q in t2_queues.items()},
            "t2_queue_total": sum(len(q) for q in t2_queues.values()),
            "exact_radius_basins": len(max_unsat_k),
            "max_proven_unsat_k": max(max_unsat_k.values()) if max_unsat_k else 0,
            "active_painless": active_t2,
            "recent_t1": recent_t1[-12:],
            "recent_t2": recent_t2[-8:],
            "updated_utc": _now_iso(),
        }
        _atomic_write_json(FN_LIVE, payload)

    # Pre-split non-overlapping seed subsets for diversity + priority
    def pick_s1_job() -> NJob | None:
        nonlocal job_seq, dup_blocked_cnt
        all_dn_and_4n = list(pools.synth4n_c1.values()) + list(pools.dn_c1.values())
        if not all_dn_and_4n:
            all_dn_and_4n = pools.legacy_low_pal[:200]
        leg_low = pools.legacy_low_pal if pools.legacy_low_pal else pools.legacy_c1

        n_parents = 3 if (s1_target_avg_dom >= 3.40 and (rng.random() < 0.55)) else 2
        chosen: list[NSeed] | None = None
        for _ in range(50):
            # Prefer pairing 4N/DN c=1 x low-pal legacy c=1 (x 3rd distinct) with ham in [140..385]
            a = rng.choice(all_dn_and_4n if rng.random() < 0.70 else leg_low)
            b_pool = leg_low if a.origin in ("DN_C1", "SYNTH4N_C1") else all_dn_and_4n
            if not b_pool:
                b_pool = pools.legacy_c1
            b = rng.choice(b_pool)
            if b.uid == a.uid:
                continue
            h1 = exact_aligned_hamming(a.arr0, b.arr0)
            if h1 < 140 or h1 > 385:
                continue
            ps = [a, b]
            if n_parents == 3:
                c_pool = list(pools.synth4n_c1.values()) or leg_low
                c = rng.choice(c_pool)
                if c.uid in (a.uid, b.uid) or exact_aligned_hamming(a.arr0, c.arr0) < 140:
                    continue
                ps.append(c)
            parent_uids = sorted(x.uid for x in ps)
            anti_k = "S1:" + "|".join(parent_uids)
            sig = f"{anti_k}@{round(s1_target_avg_dom, 1)}"
            if sig in tried_s1_key:
                dup_blocked_cnt += 1
                continue
            chosen = ps
            break

        if not chosen:
            a = rng.choice(all_dn_and_4n)
            b = rng.choice(leg_low)
            if a.uid == b.uid and len(leg_low) > 1:
                b = leg_low[(leg_low.index(b) + 1) % len(leg_low)]
            chosen = [a, b]

        doms, avg_d, hot_f = build_s1_bridge_domains(chosen, s1_target_avg_dom, rng)
        parent_uids = sorted(x.uid for x in chosen)
        anti_k = "S1:" + "|".join(parent_uids)
        sig = f"{anti_k}@{round(s1_target_avg_dom, 1)}"
        tried_s1_key.add(sig)
        job_seq += 1
        h8 = hashlib.sha256(f"{sig}:{job_seq}".encode()).hexdigest()[:8]
        pal_avg = round(sum(x.pal_full for x in chosen) / len(chosen), 4)
        return NJob(
            cid=f"S1_BR{len(chosen)}_D{avg_d:.2f}_{h8}",
            track="S1_BRIDGE",
            anti_key=anti_k,
            seed_uid=chosen[0].uid,
            n=TARGET_N,
            n_conflicts=1,
            pal_full=pal_avg,
            meta={
                "bridge_sig": sig,
                "parent_uids": parent_uids,
                "parent_origins": [x.origin for x in chosen],
                "n_parents": len(chosen),
                "avg_dom": avg_d,
                "hot_full": hot_f,
                "w_free": hot_f,
            },
            domains=doms,
            seed_int=4210000 + job_seq,
            timeout_sec=float(args.tier1_timeout),
        )

    def _s2_candidate_stream() -> list[NSeed]:
        # Prioritize zero-test low-pal legacy [0.55..0.68], fresh 4N c=1, low-pal DN <0.78, other neglected legacy
        tier_a = sorted([s for s in pools.legacy_low_pal if s.pal_full < 0.68 and s.prior_m1_runs == 0], key=lambda s: s.pal_full)
        tier_b = sorted(pools.synth4n_c1.values(), key=lambda s: (s.prior_m1_runs, s.pal_full))
        tier_c = sorted([s for s in pools.dn_c1.values() if s.pal_full < 0.78], key=lambda s: (s.prior_m1_runs, s.pal_full))
        tier_d = sorted([s for s in pools.legacy_low_pal if s.prior_m1_runs == 0], key=lambda s: s.pal_full)
        tier_e = sorted(pools.legacy_c1, key=lambda s: (s.prior_m1_runs, s.pal_full))
        return tier_a + tier_b + tier_c + tier_d + tier_e

    def pick_s2_job(used_uids: set[str]) -> NJob | None:
        nonlocal job_seq, dup_blocked_cnt
        cands = _s2_candidate_stream()
        # Sample cleanly from top slices while avoiding exact duplicate (uid, p, R)
        for seed in cands[:600]:
            if seed.uid in used_uids:
                continue
            for _ in range(4):
                doms, p, R, w_free = build_s2_modp_domains(seed, s2_target_w_free, rng)
                sig = f"{seed.uid}:mod{p}_{'_'.join(map(str, R))}"
                if sig in tried_s2_key:
                    dup_blocked_cnt += 1
                    continue
                tried_s2_key.add(sig)
                used_uids.add(seed.uid)
                job_seq += 1
                h8 = hashlib.sha256(f"{sig}:{job_seq}".encode()).hexdigest()[:8]
                return NJob(
                    cid=f"S2_M{p}_W{w_free}_{h8}",
                    track="S2_MODP",
                    anti_key=seed.uid,
                    seed_uid=seed.uid,
                    n=TARGET_N,
                    n_conflicts=1,
                    pal_full=seed.pal_full,
                    meta={
                        "seed_origin": seed.origin,
                        "slice_sig": sig,
                        "mod_p": p,
                        "res_slice": list(R),
                        "w_free": w_free,
                    },
                    domains=doms,
                    seed_int=4220000 + job_seq,
                    timeout_sec=float(args.tier1_timeout),
                )
        return None

    def pick_s3_kflip_in_band(uid: str, lo: int, hi: int, salt: int) -> int | None:
        lb = max_unsat_k.get(uid, 0)
        eff_lo = max(lo, lb + 1)
        if eff_lo > hi:
            return None
        mid = (eff_lo + hi) // 2
        cands = [mid]
        for d in range(1, hi - eff_lo + 2):
            if mid + d <= hi:
                cands.append(mid + d)
            if mid - d >= eff_lo:
                cands.append(mid - d)
        valid = [k for k in cands if (uid, k) not in tried_s3_seed_k and k > lb]
        if not valid:
            return None
        return valid[salt % min(3, len(valid))]

    def pick_s3_job(used_uids: set[str]) -> NJob | None:
        nonlocal job_seq, dup_blocked_cnt
        neg_leg = sorted([s for s in pools.legacy_low_pal if s.pal_full < 0.68], key=lambda s: (s.prior_m1_runs, s.pal_full))
        fresh_4n = sorted(pools.synth4n_c1.values(), key=lambda s: (s.prior_m1_runs, s.pal_full))
        c2_elit = sorted(pools.elite_c2.values(), key=lambda s: (s.prior_m1_runs, s.pal_full))
        other_dn = sorted(pools.dn_c1.values(), key=lambda s: (s.prior_m1_runs, s.pal_full))
        other_leg = sorted(pools.legacy_c1, key=lambda s: (s.prior_m1_runs, s.pal_full))
        ordered = neg_leg + fresh_4n + c2_elit + other_dn + other_leg

        for seed in ordered:
            if seed.uid in used_uids:
                continue
            k_val = pick_s3_kflip_in_band(seed.uid, s3_band[0], s3_band[1], job_seq + len(used_uids))
            if k_val is None:
                continue
            lb = max_unsat_k.get(seed.uid, 0)
            if k_val <= lb or (seed.uid, k_val) in tried_s3_seed_k:
                dup_blocked_cnt += 1
                continue
            tried_s3_seed_k.add((seed.uid, k_val))
            used_uids.add(seed.uid)
            job_seq += 1
            h8 = hashlib.sha256(f"S3:{seed.uid}:{k_val}:{job_seq}".encode()).hexdigest()[:8]
            return NJob(
                cid=f"S3_K{k_val}_C{seed.n_conflicts}_{h8}",
                track="S3_KFLIP",
                anti_key=seed.uid,
                seed_uid=seed.uid,
                n=TARGET_N,
                n_conflicts=seed.n_conflicts,
                pal_full=seed.pal_full,
                k_budget=k_val,
                meta={"seed_origin": seed.origin, "best_m_full": seed.best_m_full},
                arr0_list=seed.arr0.tolist(),
                conflicts=list(seed.conflicts),
                seed_int=4230000 + job_seq,
                timeout_sec=float(args.tier1_timeout),
            )
        return None

    def build_24_batch() -> list[NJob]:
        pools.poll_dynamic()
        batch: list[NJob] = []
        used_s2_uids: set[str] = set()
        used_s3_uids: set[str] = set()

        # Exact 12 / 7 / 5 = 50% / 30% / 20% orthogonal split per 24-job cycle!
        for _ in range(12):
            j = pick_s1_job()
            if j is not None:
                batch.append(j)
        for _ in range(7):
            j = pick_s2_job(used_s2_uids)
            if j is not None:
                batch.append(j)
        for _ in range(5):
            j = pick_s3_job(used_s3_uids)
            if j is not None:
                batch.append(j)

        # Fallback top-up to strictly guarantee 24/24 full utilization
        while len(batch) < 24:
            j = pick_s1_job() or pick_s2_job(used_s2_uids)
            if j is None:
                break
            batch.append(j)
        return batch

    def maybe_tune_track(tr: str) -> None:
        nonlocal s1_target_avg_dom, s2_target_w_free, s3_band
        win = tuner_wins[tr]
        if tr == "S1_BRIDGE" and len(win) >= 12:
            w = win[-12:]
            tuner_wins[tr] = []
            u = w.count("UNSAT")
            to = w.count("TIMEOUT")
            old_v = s1_target_avg_dom
            step_s1 = 0.10 if old_v >= 4.20 else 0.20
            if u >= 8 and old_v < 5.00:
                s1_target_avg_dom = min(5.00, round(old_v + step_s1, 2))
                act = f"WIDEN_+{step_s1:.2f}"
            elif to >= 10 and old_v > 2.80:
                s1_target_avg_dom = max(2.80, round(old_v - 0.10, 2))
                act = "NARROW_-0.10"
            else:
                act = "HOLD"
            append_log(FN_TUNER_LOG, {
                "ts": time.time(), "utc": _now_iso(), "track": tr, "cal": 2,
                "unsat": u, "timeout": to, "win": len(w), "action": act,
                "old_val": old_v, "new_val": s1_target_avg_dom,
            })
            print(f"[FrontN-A][TUNER S1] {act} avg_dom {old_v:.2f}->{s1_target_avg_dom:.2f} (U={u}/{len(w)})", flush=True)
        elif tr == "S2_MODP" and len(win) >= 10:
            w = win[-10:]
            tuner_wins[tr] = []
            u = w.count("UNSAT")
            to = w.count("TIMEOUT")
            old_v = s2_target_w_free
            step_s2 = 12 if old_v >= 430 else 30
            if u >= 7 and old_v < 505:
                s2_target_w_free = min(505, old_v + step_s2)
                act = f"WIDEN_+{step_s2}"
            elif to >= 8 and old_v > 90:
                s2_target_w_free = max(90, old_v - 12)
                act = "NARROW_-12"
            else:
                act = "HOLD"
            append_log(FN_TUNER_LOG, {
                "ts": time.time(), "utc": _now_iso(), "track": tr, "cal": 2,
                "unsat": u, "timeout": to, "win": len(w), "action": act,
                "old_val": old_v, "new_val": s2_target_w_free,
            })
            print(f"[FrontN-A][TUNER S2] {act} W_free {old_v}->{s2_target_w_free} (U={u}/{len(w)})", flush=True)
        elif tr == "S3_KFLIP" and len(win) >= 10:
            w = win[-10:]
            tuner_wins[tr] = []
            u = w.count("UNSAT")
            to = w.count("TIMEOUT")
            old_b = list(s3_band)
            if u >= 7:
                s3_band = [min(58, s3_band[0] + 3), min(72, s3_band[1] + 3)]
                act = "WIDEN_+3"
            elif to >= 8 and s3_band[0] > 20:
                s3_band = [max(20, s3_band[0] - 3), max(28, s3_band[1] - 3)]
                act = "NARROW_-3"
            else:
                act = "HOLD"
            append_log(FN_TUNER_LOG, {
                "ts": time.time(), "utc": _now_iso(), "track": tr, "cal": 2,
                "unsat": u, "timeout": to, "win": len(w), "action": act,
                "old_band": old_b, "new_band": list(s3_band),
            })
            print(f"[FrontN-A][TUNER S3] {act} K_band {old_b}->{s3_band} (U={u}/{len(w)})", flush=True)

    def enqueue_t2(job: NJob) -> None:
        nonlocal anti_hammer_blocked_cnt
        if t2_timeouts_by_key.get(job.anti_key, 0) >= MAX_T2_TIMEOUT_PER_SEED:
            anti_hammer_blocked_cnt += 1
            return
        q = t2_queues[job.track]
        prev = q.get(job.anti_key)
        if prev is None or job.t2_priority_key() < prev.t2_priority_key():
            q[job.anti_key] = job
        if len(q) > 80:
            ordered = sorted(q.values(), key=lambda x: x.t2_priority_key())[:80]
            q.clear()
            for x in ordered:
                q[x.anti_key] = x

    def pop_t2_round_robin(n_pick: int = 2) -> list[NJob]:
        nonlocal rr_order, anti_hammer_blocked_cnt
        # Scrub any blocked or S3 already-UNSAT items
        for tr, q in t2_queues.items():
            dead = []
            for ak, j in q.items():
                if t2_timeouts_by_key.get(ak, 0) >= MAX_T2_TIMEOUT_PER_SEED:
                    dead.append(ak)
                elif tr == "S3_KFLIP" and (j.k_budget <= max_unsat_k.get(j.seed_uid, 0) or (j.seed_uid, j.k_budget) in tried_t2_seed_k):
                    dead.append(ak)
            for ak in dead:
                q.pop(ak, None)

        picks: list[NJob] = []
        used_keys: set[str] = set()
        # Rotate rr_order starting from S1 priority -> S2 -> S3 -> ...
        for pass_i in range(n_pick):
            # Look through current rr_order starting at pass_i
            for off in range(3):
                tr = rr_order[(pass_i + off) % 3]
                q = t2_queues[tr]
                if not q:
                    continue
                ordered = sorted(q.values(), key=lambda x: x.t2_priority_key())
                picked_job = None
                for cand in ordered:
                    if cand.anti_key in used_keys:
                        continue
                    if t2_timeouts_by_key.get(cand.anti_key, 0) >= MAX_T2_TIMEOUT_PER_SEED:
                        q.pop(cand.anti_key, None)
                        anti_hammer_blocked_cnt += 1
                        continue
                    picked_job = cand
                    break
                if picked_job is not None:
                    q.pop(picked_job.anti_key, None)
                    used_keys.add(picked_job.anti_key)
                    picks.append(picked_job)
                    break
        # Advance round-robin start so all 3 tracks cycle fairly while keeping S1->S2->S3 cadence
        rr_order = rr_order[1:] + rr_order[:1]
        return picks

    print(
        f"[FrontN-A] Starting 12c 3-Track Synthesis SAT (S1=12/24 avg_dom={s1_target_avg_dom:.2f}, "
        f"S2=7/24 W={s2_target_w_free}, S3=5/24 K={s3_band}, T2={args.tier2_timeout:.0f}s MAX_TO={MAX_T2_TIMEOUT_PER_SEED})",
        flush=True,
    )
    publish_live("INIT_4N", None)

    while not world_record_found():
        batch_cycle += 1
        batch = build_24_batch()
        if not batch:
            time.sleep(10.0)
            continue

        by_tr = defaultdict(int)
        for j in batch:
            by_tr[j.track] += 1
        print(
            f"[FrontN-A][CYCLE {batch_cycle}] Dispatched {len(batch)} T1 jobs: "
            f"S1={by_tr['S1_BRIDGE']} (dom={s1_target_avg_dom:.2f}) | "
            f"S2={by_tr['S2_MODP']} (W={s2_target_w_free}) | "
            f"S3={by_tr['S3_KFLIP']} (K={s3_band})",
            flush=True,
        )

        job_by_cid = {j.cid: j for j in batch}
        publish_live("NA_TIER1_12C_CADICAL", None)

        with ProcessPoolExecutor(max_workers=cpus) as pool:
            inflight = {}
            for j in batch:
                fut = pool.submit(_t1_worker, {
                    "cid": j.cid, "track": j.track, "anti_key": j.anti_key, "seed_uid": j.seed_uid,
                    "n": j.n, "n_conflicts": j.n_conflicts, "pal_full": j.pal_full,
                    "meta": j.meta, "domains": j.domains, "arr0_list": j.arr0_list,
                    "conflicts": j.conflicts, "k_budget": j.k_budget,
                    "seed_int": j.seed_int, "timeout_sec": j.timeout_sec,
                })
                inflight[fut] = j.cid

            while inflight and not world_record_found():
                done_futs, _ = wait(list(inflight.keys()), timeout=15.0, return_when=FIRST_COMPLETED)
                if not done_futs:
                    pools.poll_dynamic()
                    continue
                for fut in done_futs:
                    cid = inflight.pop(fut)
                    res = fut.result()
                    col = res.pop("coloring", None)
                    append_log(FN_T1_LOG, res)

                    tr = res["track"]
                    st = res["status"]
                    t1_done += 1
                    track_t1_counts[tr]["total"] += 1
                    if st in ("UNSAT", "TIMEOUT", "SAT"):
                        track_t1_counts[tr][st] += 1

                    tuner_wins[tr].append(st)
                    recent_t1.append({
                        "cid": cid, "track": tr, "status": st, "wall_sec": res["wall_sec"],
                        "pal": res["pal_full"], "k": res.get("k_budget", 0),
                        "avg_dom": res.get("avg_dom"), "w_free": res.get("w_free"),
                    })
                    recent_t1 = recent_t1[-16:]
                    extra_info = (
                        f"dom={res.get('avg_dom')}" if tr == "S1_BRIDGE"
                        else (f"mod{res.get('mod_p')} W={res.get('w_free')}" if tr == "S2_MODP"
                              else f"K={res.get('k_budget')}")
                    )
                    print(
                        f"[FrontN-A][T1 #{t1_done} {tr}] {cid} ({extra_info}) pal={res['pal_full']:.4f} -> {st} ({res['wall_sec']}s)",
                        flush=True,
                    )

                    if st == "SAT" and col is not None:
                        rec = check_and_record_candidate(
                            col, k=6, source=f"front_n_t1_{tr.lower()}",
                            meta={"cid": cid, "anti_key": res["anti_key"], "track": tr},
                        )
                        if rec.get("record_found") or rec.get("prefix_record_found"):
                            print(f"[FrontN-A] *** WORLD RECORD LOCKED IN T1 ({tr}): {rec} ***", flush=True)
                            publish_live("WORLD_RECORD_FOUND", None)
                            return 0
                    elif st == "UNSAT" and tr == "S3_KFLIP":
                        uid = res["seed_uid"]
                        k_val = int(res["k_budget"])
                        if k_val > max_unsat_k.get(uid, 0):
                            max_unsat_k[uid] = k_val
                            append_log(FN_RADIUS_LOG, {
                                "ts": time.time(), "utc": _now_iso(), "seed_uid": uid,
                                "pal_full": res["pal_full"], "k_unsat": k_val,
                                "wall_sec": res["wall_sec"], "conflicts": res["conflicts"],
                            })
                    elif st == "TIMEOUT":
                        orig = job_by_cid.get(cid)
                        if orig is not None:
                            enqueue_t2(orig)

                    maybe_tune_track(tr)
                    publish_live("NA_TIER1_12C_CADICAL", None)

        if world_record_found():
            break

        # --- STAGE 2: Tier-2 12c PaInleSS (900s = 15m) with Anti-Hammering ---
        t2_picks = pop_t2_round_robin(n_pick=2)
        for j in t2_picks:
            if world_record_found():
                break
            if t2_timeouts_by_key.get(j.anti_key, 0) >= MAX_T2_TIMEOUT_PER_SEED:
                anti_hammer_blocked_cnt += 1
                continue
            if j.track == "S3_KFLIP":
                if j.k_budget <= max_unsat_k.get(j.seed_uid, 0) or (j.seed_uid, j.k_budget) in tried_t2_seed_k:
                    dup_blocked_cnt += 1
                    continue
                tried_t2_seed_k.add((j.seed_uid, j.k_budget))

            pl_info = {
                "cid": j.cid, "track": j.track, "anti_key": j.anti_key,
                "seed_uid": j.seed_uid, "pal_full": j.pal_full,
                "timeout_sec": float(args.tier2_timeout), "started_utc": _now_iso(),
            }
            publish_live("NA_TIER2_12C_PAINLESS", pl_info)
            print(
                f"[FrontN-A][T2 START 12c PaInleSS {args.tier2_timeout:.0f}s] {j.cid} ({j.track}, anti={j.anti_key})",
                flush=True,
            )
            t2_res = run_t2_painless(j, cpus=cpus, timeout_sec=float(args.tier2_timeout))
            col = t2_res.pop("coloring", None)
            append_log(FN_T2_LOG, t2_res)
            t2_done += 1
            st2 = t2_res["status"]
            track_t2_counts[j.track]["total"] += 1
            if st2 in ("UNSAT", "TIMEOUT", "SAT"):
                track_t2_counts[j.track][st2] += 1

            if st2 == "UNSAT" and j.track == "S3_KFLIP":
                if j.k_budget > max_unsat_k.get(j.seed_uid, 0):
                    max_unsat_k[j.seed_uid] = j.k_budget
                    append_log(FN_RADIUS_LOG, {
                        "ts": time.time(), "utc": _now_iso(), "seed_uid": j.seed_uid,
                        "pal_full": j.pal_full, "k_unsat": j.k_budget,
                        "wall_sec": t2_res["wall_sec"], "conflicts": -1, "tier": "T2_PAINLESS",
                    })
            elif st2 == "TIMEOUT":
                t2_timeouts_by_key[j.anti_key] += 1
                # Immediately scrub any other queued entry sharing this anti_key!
                for qq in t2_queues.values():
                    qq.pop(j.anti_key, None)

            recent_t2.append({
                "cid": j.cid, "track": j.track, "anti_key": j.anti_key,
                "status": st2, "wall_sec": t2_res["wall_sec"], "pal": j.pal_full,
            })
            recent_t2 = recent_t2[-12:]
            print(f"[FrontN-A][T2 DONE #{t2_done} {j.track}] {j.cid} -> {st2} ({t2_res['wall_sec']}s)", flush=True)

            if st2 == "SAT" and col is not None:
                rec = check_and_record_candidate(
                    col, k=6, source=f"front_n_t2_{j.track.lower()}",
                    meta={"cid": j.cid, "anti_key": j.anti_key, "track": j.track},
                )
                if rec.get("record_found") or rec.get("prefix_record_found"):
                    print(f"[FrontN-A] *** WORLD RECORD LOCKED IN T2 ({j.track}): {rec} ***", flush=True)
                    publish_live("WORLD_RECORD_FOUND", None)
                    return 0
            publish_live("NA_TIER2_12C_PAINLESS", None)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
