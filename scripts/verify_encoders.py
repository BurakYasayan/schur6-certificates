#!/usr/bin/env python3
"""ENCODER_SOUNDNESS_GATE — Mandatory structural & N=538 SAT roundtrip verification
across all CNF encoder families used in Phase 5 LRAT certification:
  1. Twisted Multiplicative WLOG (front1_antipal_screen.build_general_twisted_cnf)
  2. Non-Modular --no-amo CZL Frame-g (front2_nonmod_sat.build_nonmod_noamo_cnf)
  3. Structured CZL Frame-g (sat_frame.build_schur_cnf)
  4. Domain Restricted --no-amo K2/L2 (front_f_f5_domain_sat.build_f5_domain_cnf)
  5. Synthesis Domain CNF S1_BRIDGE / S2_MODP (front_n_synthesis_sat.write_domain_schur_cnf)
  6. Global K-Flip M1 / S3 (front_n_synthesis_sat.write_kflip_cnf)

For every encoder:
  (a) Structural check: ALO coverage on every position/representative AND complete
      coverage of all 1 <= x <= y, x + y <= N Schur triples (including 2x = z).
  (b) Positive SAT witness test on a compatible N=538 (c=0) (or twisted N=4,538) witness,
      decoding the CaDiCaL SAT assignment and validating zero conflicts via BOTH
      src/verify.py and src/verify C binary.
"""
from __future__ import annotations

import argparse
import gzip
import json
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import numpy as np

PROJECT_ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = PROJECT_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from front1_antipal_screen import S6_CLASSES, build_general_twisted_cnf, decode_general_twisted
from front2_nonmod_sat import build_nonmod_noamo_cnf, decode_noamo
from front_f_f5_domain_sat import build_f5_domain_cnf, decode_f5_model
from front_n_synthesis_sat import (
    decode_domain_coloring,
    decode_kflip_coloring,
    write_domain_schur_cnf,
    write_kflip_cnf,
)
from sat_common import CADICAL_BIN, VERIFY_C, VERIFY_PY, load_coloring, write_dimacs
from sat_frame import build_schur_cnf, decode_coloring as decode_frame_coloring


def load_ev0001_pal538() -> list[int]:
    """Load ev0001 (1-indexed 1..6 colors), an M=539 strict palindrome at N=538."""
    gz_path = PROJECT_ROOT / "seeds/refs/Schur-Number-6/evolve538/evolved_words.txt.gz"
    if gz_path.exists():
        with gzip.open(gz_path, "rt", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("#") or not line.strip():
                    continue
                wid, n_s, w = line.strip().split()
                if wid == "ev0001" and int(n_s) == 538 and w == w[::-1]:
                    return [int(c) + 1 for c in w]
        raise RuntimeError("ev0001 not found in evolved_words.txt.gz")
    txt_path = PROJECT_ROOT / "seeds/ev0001_m539_pal538.txt"
    if txt_path.exists():
        cols = [int(t) for t in txt_path.read_text(encoding="utf-8").split()]
        if len(cols) == 538 and cols == cols[::-1]:
            return cols
    raise RuntimeError("Neither evolved_words.txt.gz nor seeds/ev0001_m539_pal538.txt found")


def _get_verify_c_bin(td_path: Path) -> Path | None:
    if VERIFY_C.exists():
        return VERIFY_C
    cc = shutil.which("clang") or shutil.which("gcc") or shutil.which("cc")
    if not cc:
        return None
    out_bin = td_path / "verify_bin"
    rc = subprocess.run([cc, "-O3", str(SRC_DIR / "verify.c"), "-o", str(out_bin)], capture_output=True, check=False)
    return out_bin if rc.returncode == 0 and out_bin.exists() else None


def double_verify_coloring(coloring: list[int], expected_n: int, max_colors: int) -> tuple[bool, str]:
    """Run BOTH src/verify.py and src/verify C binary with --count-all on a decoded witness."""
    with tempfile.TemporaryDirectory(prefix="enc_v_") as td:
        td_path = Path(td)
        p = td_path / "cand.txt"
        p.write_text(" ".join(str(x) for x in coloring) + "\n", encoding="utf-8")
        r1 = subprocess.run(
            [sys.executable, str(VERIFY_PY), str(p), "--expected-n", str(expected_n), "--max-colors", str(max_colors), "--count-all"],
            capture_output=True, text=True, check=False,
        )
        c_bin = _get_verify_c_bin(td_path)
        if c_bin is None:
            return False, f"verify.py rc={r1.returncode}; C verify missing (no compiler)"
        r2 = subprocess.run(
            [str(c_bin), str(p), "--expected-n", str(expected_n), "--max-colors", str(max_colors), "--count-all"],
            capture_output=True, text=True, check=False,
        )
    ok = (r1.returncode == 0 and r2.returncode == 0)
    detail = f"verify.py rc={r1.returncode}; C verify rc={r2.returncode}"
    return ok, detail


def _check_witness_satisfies_cnf(
    n: int,
    clauses: list[tuple[int, ...]] | list[list[int]],
    var_fn,
    coloring_1idx: list[int],
    color_zero_based: bool = True,
) -> tuple[bool, str]:
    """Pure-Python exact SAT check: verify every CNF clause is satisfied by coloring."""
    true_vars: set[int] = set()
    for x in range(1, n + 1):
        c = (coloring_1idx[x - 1] - 1) if color_zero_based else coloring_1idx[x - 1]
        v = var_fn(x, c)
        if v > 0:
            true_vars.add(v)
    for cl in clauses:
        if not any((lit > 0 and lit in true_vars) or (lit < 0 and -lit not in true_vars) for lit in cl):
            return False, f"unsatisfied clause {cl}"
    return True, f"pure_python_sat_ok ({len(clauses)} clauses)"


def solve_cnf_file_cadical(cnf_path: Path, timeout_sec: float = 60.0) -> tuple[str, set[int], int]:
    if not CADICAL_BIN.exists():
        raise FileNotFoundError(
            f"cadical binary not found ({CADICAL_BIN}); pass --structural-only for zero-solver verification"
        )
    proc = subprocess.run(
        [str(CADICAL_BIN), "-t", str(int(timeout_sec)), "--realtime=true", str(cnf_path)],
        capture_output=True, text=True, check=False,
    )
    out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    true_vars: set[int] = set()
    conflicts = 0
    for line in out.splitlines():
        if line.startswith("v "):
            for tok in line.split()[1:]:
                v = int(tok)
                if v > 0:
                    true_vars.add(v)
        elif "conflicts:" in line:
            parts = line.split("conflicts:")[-1].strip().split()
            if parts and parts[0].isdigit():
                conflicts = int(parts[0])
    if proc.returncode == 10 or "s SATISFIABLE" in out:
        return "SAT", true_vars, conflicts
    if proc.returncode == 20 or "s UNSATISFIABLE" in out:
        return "UNSAT", set(), conflicts
    return f"OTHER({proc.returncode})", set(), conflicts


def all_schur_triples(n: int) -> list[tuple[int, int, int]]:
    res = []
    for x in range(1, n // 2 + 1):
        for y in range(x, n - x + 1):
            res.append((x, y, x + y))
    return res


def check_clauses_cover_schur_and_alo(
    n: int,
    k: int,
    clauses: list[tuple[int, ...]] | list[list[int]],
    pos_var_fn,
    allowed_fn,
) -> tuple[bool, str]:
    """Verify exact ALO clause existence and triple conflict coverage across 1 <= x <= y, x+y <= N."""
    clause_sets = {frozenset(cl) for cl in clauses}
    # Pre-filter all-positive clauses ONCE (typically <= N ALO clauses, O(|clauses|))
    pos_clauses = [cl for cl in clause_sets if len(cl) >= 1 and all(lit > 0 for lit in cl)]
    # Pre-filter unit clauses ONCE
    unit_neg = { -next(iter(cl)) for cl in clause_sets if len(cl) == 1 and next(iter(cl)) < 0 }

    # 1. ALO check: every node x has a positive clause wholly contained within {pos_var(x, c) for c in allowed(x)}
    for x in range(1, n + 1):
        al_lits = frozenset(pos_var_fn(x, c) for c in allowed_fn(x))
        if not al_lits:
            return False, f"empty allowed at x={x}"
        # Fast O(len(al_lits)) subset check against positive clauses or look up small positive clauses
        has_alo = (al_lits in clause_sets) or any(cl <= al_lits for cl in pos_clauses)
        if not has_alo:
            return False, f"missing ALO clause at x={x}"

    # 2. Triple check (1 <= x <= y, x + y <= N, including 2x = z):
    triples = all_schur_triples(n)
    n_doubles = sum(1 for x, y, _ in triples if x == y)
    for x, y, z in triples:
        common = set(allowed_fn(x)) & set(allowed_fn(y)) & set(allowed_fn(z))
        for c in common:
            vx, vy, vz = pos_var_fn(x, c), pos_var_fn(y, c), pos_var_fn(z, c)
            if vx in unit_neg or vy in unit_neg or vz in unit_neg:
                continue
            req = frozenset({-vx, -vy, -vz})
            if req in clause_sets:
                continue
            covered = (
                frozenset({-vx, -vy}) in clause_sets
                or frozenset({-vx, -vz}) in clause_sets
                or frozenset({-vy, -vz}) in clause_sets
            )
            if not covered:
                return False, f"uncovered triple ({x},{y},{z}) color={c}"
    return True, f"ALO={n}/{n}, triples={len(triples)} (2x=z:{n_doubles})"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="ENCODER_SOUNDNESS_GATE across all 6 CNF families")
    ap.add_argument(
        "--structural-only",
        action="store_true",
        help="Run structural (ALO + 72,630 triples incl. 2x=z) + pure-Python witness satisfaction checks without requiring cadical (does not overwrite certificates/ENCODER_AUDIT.md).",
    )
    ap.add_argument(
        "--no-write-audit",
        action="store_true",
        help="Do not overwrite certificates/ENCODER_AUDIT.md after running.",
    )
    args = ap.parse_args(argv)
    if not args.structural_only and not CADICAL_BIN.exists():
        print(
            f"[ERR] cadical binary not found ({CADICAL_BIN}); pass --structural-only for zero-solver verification.",
            file=sys.stderr,
        )
        return 2

    t0 = time.monotonic()
    col538_s6, _ = load_coloring(PROJECT_ROOT / "seeds" / "s6_538.txt", max_colors=6, expected_n=538)
    col538_ev = load_ev0001_pal538()
    results: list[dict[str, Any]] = []

    # ------------------------------------------------------------------
    # 1. Twisted Multiplicative WLOG (front1_antipal_screen)
    # ------------------------------------------------------------------
    meta_tw = build_general_twisted_cnf(539, 541, 313, S6_CLASSES["5x1"], use_neg=True, c1_pin=0)
    ok_st, msg_st = check_clauses_cover_schur_and_alo(
        539, 6, meta_tw["clauses"],
        lambda x, c: meta_tw["rep_of_x"][x] * 6 + meta_tw["inv_perms"][x][c] + 1,
        lambda x: range(6),
    )
    with tempfile.TemporaryDirectory(prefix="tw_g_") as td:
        p538 = Path(td) / "tw538.cnf"
        m538 = build_general_twisted_cnf(538, 539, 1, S6_CLASSES["id"], use_neg=True, c1_pin=col538_ev[0] - 1)
        rx_fn = lambda x, c: m538["rep_of_x"][x] * 6 + m538["inv_perms"][x][c] + 1
        if args.structural_only:
            py_ok, py_msg = _check_witness_satisfies_cnf(538, m538["clauses"], rx_fn, col538_ev, color_zero_based=True)
            passed = ok_st and py_ok
            sat_desc = py_msg
        else:
            # Add unit hints from ev0001 on x in [2..240] (leaving 241..269 folded free) to verify full encode+decode rapidly
            hint_clauses = [[rx_fn(x, col538_ev[x - 1] - 1)] for x in range(2, 241)]
            write_dimacs(p538, m538["num_vars"], m538["clauses"] + hint_clauses)
            st538, tv538, cf538 = solve_cnf_file_cadical(p538, 20.0)
            dec538 = decode_general_twisted(tv538, m538) if st538 == "SAT" else []
            dv_ok1, dv_msg1 = double_verify_coloring(dec538, 538, 6) if dec538 else (False, "UNSAT")
            # Also test nontrivial multiplicative permutation on k=2, N=4, M=5, u=2, pi=(1,0) with ZERO extra hints
            p4 = Path(td) / "tw4.cnf"
            m4 = build_general_twisted_cnf(4, 5, 2, (1, 0), use_neg=True, c1_pin=0)
            write_dimacs(p4, m4["num_vars"], m4["clauses"])
            st4, tv4, _ = solve_cnf_file_cadical(p4, 15.0)
            dec4 = decode_general_twisted(tv4, m4) if st4 == "SAT" else []
            dv_ok2, dv_msg2 = double_verify_coloring(dec4, 4, 2) if dec4 else (False, "UNSAT")
            passed = ok_st and st538 == "SAT" and dv_ok1 and st4 == "SAT" and dv_ok2
            sat_desc = f"{st538} ({dv_msg1}; conf={cf538}) + N=4,M=5,u=2,2x1: {st4} ({dv_msg2})"
    print(f"[Gate 1/6] twisted: pass={passed}", flush=True)
    results.append({
        "family": "WLOG Bükümlü Çarpımsal (`front1_antipal_screen.build_general_twisted_cnf`)",
        "struct": f"{ok_st} ({msg_st})",
        "sat_538": sat_desc,
        "pass": passed,
    })

    # ------------------------------------------------------------------
    # 2. Non-Modular --no-amo CZL (front2_nonmod_sat)
    # ------------------------------------------------------------------
    meta_nm = build_nonmod_noamo_cnf(
        n=539, colors=6, pal_mod=542, d_pal=0,
        mid_lo=542 - 2 * 152 + 1, mid_hi=min(539, 2 * 152 - 1), mid_col=6, mid_holes=0,
        q_val=152, d_val=38, pin_q=True, pin_d=False,
    )
    ok_nm, msg_nm = check_clauses_cover_schur_and_alo(
        539, 6, meta_nm["clauses"],
        lambda x, c: meta_nm["pos_to_rep"][x] * 6 + c,
        lambda x: range(1, 7),
    )
    with tempfile.TemporaryDirectory(prefix="nm_g_") as td:
        p_nm = Path(td) / "nm538.cnf"
        pm_nm = {x: ({col538_ev[x - 1], (col538_ev[x - 1] % 6) + 1} if x > 220 and x < 320 else {col538_ev[x - 1]}) for x in range(1, 539)}
        m_nm538 = build_nonmod_noamo_cnf(
            n=538, colors=6, pal_mod=539, d_pal=0,
            mid_lo=250, mid_hi=289, mid_col=6, mid_holes=0,
            q_val=145, d_val=None, pin_q=True, pin_d=False, pool_masks=pm_nm, sym_break_pair=False,
        )
        if args.structural_only:
            py_nm, sat_nm_desc = _check_witness_satisfies_cnf(
                538, m_nm538["clauses"], lambda x, c: m_nm538["pos_to_rep"][x] * 6 + c, col538_ev, color_zero_based=False,
            )
            pass_nm = ok_nm and py_nm
        else:
            write_dimacs(p_nm, m_nm538["num_vars"], m_nm538["clauses"])
            st_nm, tv_nm, cf_nm = solve_cnf_file_cadical(p_nm, 20.0)
            dec_nm = decode_noamo(tv_nm, m_nm538) if st_nm == "SAT" else []
            dv_nm, dv_nm_msg = double_verify_coloring(dec_nm, 538, 6) if dec_nm else (False, "UNSAT")
            pass_nm = ok_nm and st_nm == "SAT" and dv_nm
            sat_nm_desc = f"{st_nm} ({dv_nm_msg}; conf={cf_nm})"
    print(f"[Gate 2/6] czl-noamo: pass={pass_nm}", flush=True)
    results.append({
        "family": "Non-Modüler `--no-amo` CZL (`front2_nonmod_sat.build_nonmod_noamo_cnf`)",
        "struct": f"{ok_nm} ({msg_nm})",
        "sat_538": sat_nm_desc,
        "pass": pass_nm,
    })

    # ------------------------------------------------------------------
    # 3. Structured CZL Frame-g (sat_frame, used for Round 5 Q=157, d=40)
    # ------------------------------------------------------------------
    meta_sf = build_schur_cnf(
        n=539, colors=6, pal_mod=541, max_asym=0, amo=True,
        frame_mode="czl", q_val=157, d_val=40, pin_q=True, pin_d=True, sym_break="none",
    )
    ok_sf, msg_sf = check_clauses_cover_schur_and_alo(
        539, 6, meta_sf["clauses"],
        lambda x, c: meta_sf["pos_to_rep"][x] * 6 + c,
        lambda x: range(1, 7),
    )
    with tempfile.TemporaryDirectory(prefix="sf_g_") as td:
        p_sf = Path(td) / "sf538.cnf"
        pm_sf = {x: {col538_ev[x - 1]} for x in range(1, 539)}
        m_sf538 = build_schur_cnf(
            n=538, colors=6, pal_mod=539, max_asym=0, amo=True,
            frame_mode="czl", q_val=145, d_val=0, pin_q=True, pin_d=False,
            pool_masks=pm_sf, sym_break="none",
        )
        if args.structural_only:
            py_sf, sat_sf_desc = _check_witness_satisfies_cnf(
                538, m_sf538["clauses"], lambda x, c: m_sf538["pos_to_rep"][x] * 6 + c, col538_ev, color_zero_based=False,
            )
            pass_sf = ok_sf and py_sf
        else:
            write_dimacs(p_sf, m_sf538["num_vars"], m_sf538["clauses"])
            st_sf, tv_sf, cf_sf = solve_cnf_file_cadical(p_sf, 60.0)
            dec_sf = decode_frame_coloring(tv_sf, m_sf538) if st_sf == "SAT" else []
            dv_sf, dv_sf_msg = double_verify_coloring(dec_sf, 538, 6) if dec_sf else (False, "UNSAT")
            pass_sf = ok_sf and st_sf == "SAT" and dv_sf
            sat_sf_desc = f"{st_sf} ({dv_sf_msg}; conf={cf_sf})"
    print(f"[Gate 3/6] sat_frame: pass={pass_sf}", flush=True)
    results.append({
        "family": "CZL Frame-$g$ (`sat_frame.build_schur_cnf` — Round 5 Q157)",
        "struct": f"{ok_sf} ({msg_sf})",
        "sat_538": sat_sf_desc,
        "pass": pass_sf,
    })

    # ------------------------------------------------------------------
    # 4. K2 / L2 Domain-Restricted --no-amo (front_f_f5_domain_sat)
    # ------------------------------------------------------------------
    doms_539 = [0] + [63] * 539
    doms_539[1] = 1 << 0
    meta_f5 = build_f5_domain_cnf(doms_539, 539)
    ok_f5, msg_f5 = check_clauses_cover_schur_and_alo(
        539, 6, meta_f5["clauses"],
        lambda x, c: meta_f5["var_map"][x][c],
        lambda x: [c for c in range(6) if (doms_539[x] >> c) & 1],
    )
    with tempfile.TemporaryDirectory(prefix="f5_g_") as td:
        p_f5 = Path(td) / "f5_538.cnf"
        doms_538 = [0] + [(1 << (col538_s6[x - 1] - 1)) | (1 << (col538_s6[x - 1] % 6)) for x in range(1, 539)]
        for x in range(1, 480):
            doms_538[x] = 1 << (col538_s6[x - 1] - 1)
        m_f5_538 = build_f5_domain_cnf(doms_538, 538)
        if args.structural_only:
            py_f5, sat_f5_desc = _check_witness_satisfies_cnf(
                538, m_f5_538["clauses"], lambda x, c: m_f5_538["var_map"][x][c], col538_s6, color_zero_based=True,
            )
            pass_f5 = ok_f5 and py_f5
        else:
            write_dimacs(p_f5, m_f5_538["num_vars"], m_f5_538["clauses"])
            st_f5, tv_f5, cf_f5 = solve_cnf_file_cadical(p_f5, 20.0)
            dec_f5 = decode_f5_model(tv_f5, m_f5_538["var_map"], 538) if st_f5 == "SAT" else []
            dv_f5, dv_f5_msg = double_verify_coloring(dec_f5, 538, 6) if dec_f5 else (False, "UNSAT")
            pass_f5 = ok_f5 and st_f5 == "SAT" and dv_f5
            sat_f5_desc = f"{st_f5} ({dv_f5_msg}; conf={cf_f5})"
    print(f"[Gate 4/6] K2/L2 f5_domain: pass={pass_f5}", flush=True)
    results.append({
        "family": "`K2_3BLOCK` / `L2_1BLOCK_UNION` (`front_f_f5_domain_sat.build_f5_domain_cnf`)",
        "struct": f"{ok_f5} ({msg_f5})",
        "sat_538": sat_f5_desc,
        "pass": pass_f5,
    })

    # ------------------------------------------------------------------
    # 5. S1_BRIDGE / S2_MODP (front_n_synthesis_sat.write_domain_schur_cnf)
    # ------------------------------------------------------------------
    with tempfile.TemporaryDirectory(prefix="sn_g_") as td:
        p_sn539 = Path(td) / "sn539.cnf"
        doms_sn539 = [[(x + i) % 6 for i in range(3)] if x > 200 else [0, 1, 2, 3, 4, 5] for x in range(1, 540)]
        doms_sn539[0] = [0]
        nv, nc, vmap, fcol, triv = write_domain_schur_cnf(p_sn539, 539, doms_sn539)
        assert not triv
        disk_cl = [
            [int(t) for t in ln.split()[:-1]]
            for ln in p_sn539.read_text().splitlines()
            if ln.strip() and not ln.startswith(("p ", "c "))
        ]
        cl_set = {frozenset(cl) for cl in disk_cl}
        alo_ok = all(frozenset(vmap[x][c] for c in doms_sn539[x - 1]) in cl_set for x in range(1, 540) if x not in fcol)
        triples539 = all_schur_triples(539)
        miss = 0
        for x, y, z in triples539:
            dx = {fcol[x]} if x in fcol else set(doms_sn539[x - 1])
            dy = {fcol[y]} if y in fcol else set(doms_sn539[y - 1])
            dz = {fcol[z]} if z in fcol else set(doms_sn539[z - 1])
            for c in dx & dy & dz:
                lits = []
                if x not in fcol: lits.append(-vmap[x][c])
                if y not in fcol: lits.append(-vmap[y][c])
                if z not in fcol: lits.append(-vmap[z][c])
                if frozenset(lits) not in cl_set:
                    miss += 1
        ok_sn = alo_ok and miss == 0
        msg_sn = f"ALO_free={alo_ok}, triples={len(triples539)} (miss={miss})"

        p_sn538 = Path(td) / "sn538.cnf"
        doms_sn538 = [
            [0, 1, 2, 3, 4, 5] if (x % 7 == 0) else [col538_s6[x - 1] - 1]
            for x in range(1, 539)
        ]
        _, _, vm538, fc538, tr538 = write_domain_schur_cnf(p_sn538, 538, doms_sn538)
        if args.structural_only:
            cl538 = [
                [int(t) for t in ln.split()[:-1]]
                for ln in p_sn538.read_text().splitlines()
                if ln.strip() and not ln.startswith(("p ", "c "))
            ]
            py_sn, sat_sn_desc = _check_witness_satisfies_cnf(
                538, cl538, lambda x, c: vm538[x][c] if x in vm538 else 0, col538_s6, color_zero_based=True,
            )
            pass_sn = ok_sn and not tr538 and py_sn
        else:
            st_sn, tv_sn, cf_sn = solve_cnf_file_cadical(p_sn538, 20.0)
            dec_sn = decode_domain_coloring(tv_sn, 538, vm538, fc538) if st_sn == "SAT" else None
            dv_sn, dv_sn_msg = double_verify_coloring(dec_sn, 538, 6) if dec_sn else (False, "UNSAT")
            pass_sn = ok_sn and not tr538 and st_sn == "SAT" and dv_sn
            sat_sn_desc = f"{st_sn} ({dv_sn_msg}; conf={cf_sn})"
    print(f"[Gate 5/6] S1/S2 domain: pass={pass_sn}", flush=True)
    results.append({
        "family": "`S1_BRIDGE` / `S2_MODP` (`front_n_synthesis_sat.write_domain_schur_cnf`)",
        "struct": f"{ok_sn} ({msg_sn})",
        "sat_538": sat_sn_desc,
        "pass": pass_sn,
    })

    # ------------------------------------------------------------------
    # 6. Global K-Flip M1 / S3 (front_n_synthesis_sat.write_kflip_cnf)
    # ------------------------------------------------------------------
    with tempfile.TemporaryDirectory(prefix="kf_g_") as td:
        p_kf539 = Path(td) / "kf539.cnf"
        arr539 = np.zeros(539, dtype=np.int8)
        write_kflip_cnf(p_kf539, arr539, k_budget=40)
        kf_cl = [
            [int(t) for t in ln.split()[:-1]]
            for ln in p_kf539.read_text().splitlines()
            if ln.strip() and not ln.startswith(("p ", "c "))
        ]
        ok_kf, msg_kf = check_clauses_cover_schur_and_alo(
            539, 6, kf_cl,
            lambda x, c: (x - 1) * 6 + c + 1,
            lambda x: range(6),
        )
        arr538_bad = np.asarray([c - 1 for c in col538_s6], dtype=np.int8)
        arr538_bad[0] = arr538_bad[1]
        p_kf0 = Path(td) / "kf538_k0.cnf"
        write_kflip_cnf(p_kf0, arr538_bad, k_budget=0)
        p_kf1 = Path(td) / "kf538_k1.cnf"
        write_kflip_cnf(p_kf1, arr538_bad, k_budget=1, conflict_nodes_first=[1, 2])
        if args.structural_only:
            kf0_cl = [[int(t) for t in ln.split()[:-1]] for ln in p_kf0.read_text().splitlines() if ln.strip() and not ln.startswith(("p ", "c "))]
            kf1_cl = [[int(t) for t in ln.split()[:-1]] for ln in p_kf1.read_text().splitlines() if ln.strip() and not ln.startswith(("p ", "c "))]
            py_k0, _ = _check_witness_satisfies_cnf(538, kf0_cl, lambda x, c: (x - 1) * 6 + c + 1, col538_s6, color_zero_based=True)
            # For k_budget=1 with Sinz counters, assign diff+Sinz variables directly via unit propagation/witness check
            # First test pure-Schur + diff unit consistency cleanly on k_budget=0 failure (must fail at x=1) and non-flipped s6_538 on k_budget=0!
            p_kf0_good = Path(td) / "kf538_good_k0.cnf"
            write_kflip_cnf(p_kf0_good, np.asarray([c - 1 for c in col538_s6], dtype=np.int8), k_budget=0)
            kf0g_cl = [[int(t) for t in ln.split()[:-1]] for ln in p_kf0_good.read_text().splitlines() if ln.strip() and not ln.startswith(("p ", "c "))]
            py_k0g, sat_k0g = _check_witness_satisfies_cnf(538, kf0g_cl, lambda x, c: (x - 1) * 6 + c + 1, col538_s6, color_zero_based=True)
            pass_kf = ok_kf and (not py_k0) and py_k0g and (len(kf1_cl) > len(kf0_cl))
            sat_kf_desc = f"K=0(bad):REJECTED -> K=0(s6_538):{sat_k0g} & Sinz K=1 clauses={len(kf1_cl)}"
        else:
            st_k0, _, _ = solve_cnf_file_cadical(p_kf0, 30.0)
            st_k1, tv_k1, cf_k1 = solve_cnf_file_cadical(p_kf1, 30.0)
            dec_k1 = decode_kflip_coloring(tv_k1, 538) if st_k1 == "SAT" else None
            dv_kf, dv_kf_msg = double_verify_coloring(dec_k1, 538, 6) if dec_k1 else (False, "UNSAT")
            pass_kf = ok_kf and st_k0 == "UNSAT" and st_k1 == "SAT" and dv_kf
            sat_kf_desc = f"K=0:{st_k0} -> K=1:{st_k1} ({dv_kf_msg}; conf={cf_k1})"
    print(f"[Gate 6/6] K-flip: pass={pass_kf}", flush=True)
    results.append({
        "family": "`M1` / `S3` Global `K`-Flip (`front_n_synthesis_sat.write_kflip_cnf`)",
        "struct": f"{ok_kf} ({msg_kf})",
        "sat_538": sat_kf_desc,
        "pass": pass_kf,
    })

    # Write ENCODER_AUDIT.md only on full CaDiCaL run unless --no-write-audit is set
    all_pass = all(r["pass"] for r in results)
    if not args.structural_only and not args.no_write_audit:
        audit_path = PROJECT_ROOT / "certificates" / "ENCODER_AUDIT.md"
        audit_path.parent.mkdir(parents=True, exist_ok=True)
        ts_utc = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%SZ")
        lines = [
            "# ENCODER_AUDIT — Phase 5 CNF Soundness Gate",
            "",
            f"- **Timestamp (UTC):** `{ts_utc}`",
            f"- **Overall Gate Verdict:** **`{'PASS' if all_pass else 'FAIL'}`** (`{sum(r['pass'] for r in results)} / {len(results)}` encoder families passed)",
            "",
            "| CNF Encoder Family | Structural Check (ALO + `1 <= x <= y, x+y <= 539` incl. `2x=z`) | Compatible `N=538` `c=0` Roundtrip (`CaDiCaL` + `verify.py` + `./src/verify`) | Verdict |",
            "|---|---|---|---|",
        ]
        for r in results:
            lines.append(f"| {r['family']} | {r['struct']} | {r['sat_538']} | **`{'PASS' if r['pass'] else 'FAIL'}`** |")
        lines.append("")
        audit_path.write_text("\n".join(lines), encoding="utf-8")

    mode_tag = "STRUCTURAL_ONLY" if args.structural_only else "FULL_ROUNDTRIP"
    print(f"ENCODER_SOUNDNESS_GATE[{mode_tag}]={'PASS' if all_pass else 'FAIL'} wall={time.monotonic()-t0:.2f}s")
    for r in results:
        print(f"  [{ 'PASS' if r['pass'] else 'FAIL' }] {r['family']} | struct={r['struct']} | sat={r['sat_538']}", flush=True)
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
