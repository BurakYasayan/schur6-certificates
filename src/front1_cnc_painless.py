#!/usr/bin/env python3
"""Front 1: Real Cube-and-Conquer (march_cu + CaDiCaL inccnf), PaInleSS Clause-Sharing SAT,
and Twisted-Orbit Homotopy -> SAT Bridge.

Targets:
  1A: M=541 u=313 pi=5x1 (324 vars) -- exhaustive WLOG CnC
  1B: M=571 u=90 pi=5x1 (342 vars), M=569 u=76 pi=4x1_2 (426 vars), M=577 u=152 pi=4x1_2 (432 vars)
  1C: 936-var palindromic-folded freeze2 & 1,644-var s6_538 2-color skeleton via PaInleSS clause-sharing
  1D: Twisted orbit homotopy (release 4..12 conflicting orbits -> Kissat/CaDiCaL non-modular SAT)
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Sequence

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from record_guard import check_and_record_candidate, world_record_found
from sat_common import (
    CADICAL_BIN,
    KISSAT_BIN,
    PROJECT_ROOT,
    TOOLS_DIR,
    find_schur_conflicts,
    load_coloring,
    solve_clauses,
    write_dimacs,
)
from sat_twist import (
    NAMED_PERMS,
    build_twisted_orbits,
    detect_dominant_pal_mod,
    perm_inv,
)

MARCH_CU_BIN = TOOLS_DIR / "CnC" / "march_cu" / "march_cu"
PAINLESS_BIN = TOOLS_DIR / "painless" / "painless"


def wlog_c1_representatives(pi_name: str, allowed_c1: Sequence[int]) -> list[int]:
    """Return exact WLOG equivalence-class representatives for c(1) under Centralizer(pi)."""
    pi = NAMED_PERMS[pi_name]
    k = len(pi)
    # Two colors are equivalent if they lie in the same cycle of pi (cycles of same length can also
    # be swapped by centralizer, so keep one representative per cycle-length equivalence class!).
    visited = [False] * k
    cycles: list[list[int]] = []
    for c in range(k):
        if visited[c]:
            continue
        cyc = []
        cur = c
        while not visited[cur]:
            visited[cur] = True
            cyc.append(cur)
            cur = pi[cur]
        cycles.append(cyc)
    # Group cycles by length; all colors in cycles of the same length are symmetric under Centralizer(pi).
    by_len: dict[int, list[int]] = {}
    for cyc in cycles:
        by_len.setdefault(len(cyc), []).extend(cyc)
    al_set = set(allowed_c1)
    reps: list[int] = []
    for length in sorted(by_len.keys(), reverse=True):
        cands = [c for c in sorted(by_len[length]) if c in al_set]
        if cands:
            reps.append(cands[0])
    return reps


def build_twisted_cnf(
    N: int,
    M: int,
    u: int,
    pi_name: str,
    use_neg: bool = True,
    c1_pin: int | None = None,
    decouple_singular: bool = True,
) -> dict[str, Any]:
    """Build exact twisted multiplicative symmetry CNF (non-modular, no-AMO)."""
    pi = NAMED_PERMS[pi_name]
    K = len(pi)
    rep_of_x, perm_of_x, allowed_of_rep, stats = build_twisted_orbits(
        N, M, u, pi, use_neg=use_neg, decouple_singular=decouple_singular
    )
    if stats["empty_reps"] > 0:
        return {"trivial_unsat": True, "stats": stats}

    num_reps = stats["num_reps"]
    inv_perms = [perm_inv(p) for p in perm_of_x]

    def var_rep(r: int, c: int) -> int:
        return r * K + c + 1

    def var_x(x: int, c: int) -> int:
        return var_rep(rep_of_x[x], inv_perms[x][c])

    clauses: list[list[int]] = []
    for r in range(num_reps):
        al = allowed_of_rep[r]
        clauses.append([var_rep(r, c) for c in al])
        al_set = set(al)
        for c in range(K):
            if c not in al_set:
                clauses.append([-var_rep(r, c)])

    if c1_pin is not None:
        clauses.append([var_x(1, c1_pin)])

    seen: set[tuple[int, ...]] = set()
    for x in range(1, N + 1):
        for y in range(x, N + 1):
            z = x + y
            if z > N:
                break
            for c in range(K):
                vx = var_x(x, c)
                vy = var_x(y, c)
                vz = var_x(z, c)
                lits = sorted({-vx, -vy, -vz})
                key = tuple(lits)
                if key not in seen:
                    seen.add(key)
                    clauses.append(lits)

    return {
        "trivial_unsat": False,
        "N": N,
        "K": K,
        "num_vars": num_reps * K,
        "clauses": clauses,
        "rep_of_x": rep_of_x,
        "inv_perms": inv_perms,
        "allowed_of_rep": allowed_of_rep,
        "stats": stats,
    }


def decode_twisted_model(true_vars: set[int], meta: dict[str, Any]) -> list[int]:
    N = meta["N"]
    K = meta["K"]
    rep_of_x = meta["rep_of_x"]
    inv_perms = meta["inv_perms"]
    coloring = []
    for x in range(1, N + 1):
        chosen = None
        for c in range(K):
            v = rep_of_x[x] * K + inv_perms[x][c] + 1
            if v in true_vars:
                chosen = c + 1
                break
        if chosen is None:
            raise RuntimeError(f"Unassigned position x={x}")
        coloring.append(chosen)
    return coloring


def generate_cubes_march_cu(
    cnf_path: Path,
    num_vars: int,
    target_min: int = 60,
    target_max: int = 260,
    max_time_per_try: float = 15.0,
) -> tuple[list[list[int]], str]:
    """Run march_cu with adaptive cutoff (-n) to produce target_min..target_max cubes."""
    if not MARCH_CU_BIN.exists():
        return [], "march_cu_missing"

    # For ~300-450 var Schur formulas, active vars drop rapidly; try sensible -n cutoffs
    # Higher -n => shallower tree (fewer cubes); lower -n => deeper tree (more cubes).
    # Also try -d (explicit depth 6..8 -> 64..256 cubes) if -n doesn't hit the sweet spot!
    candidates: list[list[str]] = []
    for frac in (0.72, 0.65, 0.58, 0.50, 0.80, 0.42):
        n_cut = max(20, int(num_vars * frac))
        candidates.append(["-n", str(n_cut)])
    for depth in (7, 6, 8):
        candidates.append(["-d", str(depth)])

    best_cubes: list[list[int]] = []
    best_note = "no_cubes"
    for flags in candidates:
        cube_file = cnf_path.with_suffix(".cubes")
        if cube_file.exists():
            cube_file.unlink()
        cmd = [str(MARCH_CU_BIN), str(cnf_path), "-o", str(cube_file), *flags]
        try:
            proc = subprocess.run(
                cmd, capture_output=True, text=True, timeout=max_time_per_try, check=False
            )
        except subprocess.TimeoutExpired:
            continue
        if not cube_file.exists():
            continue
        cubes: list[list[int]] = []
        for line in cube_file.read_text(encoding="utf-8", errors="replace").splitlines():
            line = line.strip()
            if line.startswith("a "):
                toks = [int(t) for t in line.split()[1:] if t != "0"]
                cubes.append(toks)
        if not cubes:
            # Check if march_cu itself refuted it (empty cube list and says 0 cubes)
            if "number of cubes 0" in proc.stdout or "c number of cubes 0" in proc.stdout:
                return [], f"march_cu_refuted({' '.join(flags)})"
            continue
        if target_min <= len(cubes) <= target_max:
            return cubes, f"march_cu({' '.join(flags)}, cubes={len(cubes)})"
        # Keep closest to middle of target range
        mid = (target_min + target_max) // 2
        if not best_cubes or abs(len(cubes) - mid) < abs(len(best_cubes) - mid):
            best_cubes = cubes
            best_note = f"march_cu({' '.join(flags)}, cubes={len(cubes)})"

    return best_cubes, best_note


def generate_3level_cubes(meta: dict[str, Any], c1_pin: int) -> list[list[int]]:
    """Exact exhaustive fallback branching on c(2), c(3), c(4) (always complete partition!)."""
    K = meta["K"]
    rep_of_x = meta["rep_of_x"]
    inv_perms = meta["inv_perms"]
    allowed_of_rep = meta["allowed_of_rep"]

    def var_x(x: int, c: int) -> int:
        return rep_of_x[x] * K + inv_perms[x][c] + 1

    # Pick first 3 positions in distinct orbits from rep(1)
    r_used = {rep_of_x[1]}
    branch_xs: list[int] = []
    for x in range(2, meta["N"] + 1):
        rx = rep_of_x[x]
        if rx not in r_used:
            r_used.add(rx)
            branch_xs.append(x)
            if len(branch_xs) == 3:
                break

    cubes: list[list[int]] = [[]]
    for x in branch_xs:
        al = [c for c in range(K) if inv_perms[x][c] in allowed_of_rep[rep_of_x[x]]]
        # Exclude c1_pin when x == 2 (since 1+1=2!)
        if x == 2:
            al = [c for c in al if c != c1_pin]
        next_cubes: list[list[int]] = []
        for cb in cubes:
            for c in al:
                # Mutually exclusive & exhaustive: var_x(x, c) true, earlier colors false
                lits = list(cb) + [var_x(x, c)]
                next_cubes.append(lits)
        cubes = next_cubes
    return cubes


def _parse_cadical_out(stdout: str, stderr: str) -> dict[str, Any]:
    text = stdout + "\n" + stderr
    status = "TIMEOUT"
    true_vars: set[int] = set()
    if "\ns SATISFIABLE" in stdout or stdout.startswith("s SATISFIABLE"):
        status = "SAT"
        for line in stdout.splitlines():
            if line.startswith("v ") or line == "v":
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v > 0:
                        true_vars.add(v)
    elif "\ns UNSATISFIABLE" in stdout or stdout.startswith("s UNSATISFIABLE"):
        status = "UNSAT"
    m_conf = re.search(r"^c\s+conflicts:\s+(\d+)", text, re.MULTILINE)
    m_dec = re.search(r"^c\s+decisions:\s+(\d+)", text, re.MULTILINE)
    return {
        "status": status,
        "true_vars": true_vars,
        "conflicts": int(m_conf.group(1)) if m_conf else 0,
        "decisions": int(m_dec.group(1)) if m_dec else 0,
    }


def _solve_icnf_batch(
    batch_id: int,
    clauses: list[list[int]],
    cubes: list[list[int]],
    timeout_sec: float,
    seed: int,
    work_dir: Path,
) -> dict[str, Any]:
    icnf_path = work_dir / f"batch_{batch_id:03d}.icnf"
    with icnf_path.open("w", encoding="utf-8") as fh:
        fh.write("p inccnf\n")
        for cl in clauses:
            fh.write(" ".join(str(x) for x in cl) + " 0\n")
        for cb in cubes:
            fh.write("a " + " ".join(str(x) for x in cb) + " 0\n")

    t_int = max(1, int(round(timeout_sec)))
    cmd = [
        str(CADICAL_BIN),
        "--sat",
        "-t",
        str(t_int),
        "--realtime=true",
        f"--seed={abs(seed) % 2000000000}",
        str(icnf_path),
    ]
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd, capture_output=True, text=True, timeout=timeout_sec + 20.0, check=False
        )
        res = _parse_cadical_out(proc.stdout, proc.stderr)
    except subprocess.TimeoutExpired as exc:
        out = (exc.stdout or b"").decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = (exc.stderr or b"").decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        res = _parse_cadical_out(out, err)
        res["status"] = "TIMEOUT"
    finally:
        try:
            icnf_path.unlink()
        except OSError:
            pass
    res["batch_id"] = batch_id
    res["num_cubes"] = len(cubes)
    res["wall_sec"] = round(time.monotonic() - t0, 3)
    return res


def run_cnc_twisted(
    N: int,
    M: int,
    u: int,
    pi_name: str,
    workers: int = 8,
    timeout_per_batch: float = 900.0,
    seed: int = 1,
    target_min_cubes: int = 60,
    target_max_cubes: int = 250,
) -> dict[str, Any]:
    """Exhaustive WLOG Cube-and-Conquer on twisted space (N, M, u, pi_name)."""
    t0 = time.monotonic()
    pi = NAMED_PERMS[pi_name]
    rep_of_x, perm_of_x, allowed_of_rep, base_stats = build_twisted_orbits(N, M, u, pi, use_neg=True)
    if base_stats["empty_reps"] > 0:
        return {"status": "UNSAT", "reason": "empty_orbit_domain", "N": N, "M": M, "u": u, "pi": pi_name}

    inv_p1 = perm_inv(perm_of_x[1])
    al1 = [c for c in range(len(pi)) if inv_p1[c] in allowed_of_rep[rep_of_x[1]]]
    wlog_c1s = wlog_c1_representatives(pi_name, al1)

    branch_reports: list[dict[str, Any]] = []
    total_conflicts = 0
    total_decisions = 0
    all_unsat = True

    with tempfile.TemporaryDirectory(prefix=f"cnc_M{M}_u{u}_") as td:
        work_dir = Path(td)
        for c1_pin in wlog_c1s:
            if world_record_found():
                break
            meta = build_twisted_cnf(N, M, u, pi_name, use_neg=True, c1_pin=c1_pin)
            if meta["trivial_unsat"]:
                branch_reports.append({"c1_pin": c1_pin, "status": "UNSAT", "reason": "trivial"})
                continue

            cnf_path = work_dir / f"c1_{c1_pin}.cnf"
            write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])

            cubes, cube_note = generate_cubes_march_cu(
                cnf_path, meta["num_vars"], target_min=target_min_cubes, target_max=target_max_cubes
            )
            if cube_note.startswith("march_cu_refuted"):
                # Independently verify with CaDiCaL directly before trusting 0-cube UNSAT!
                ver_res = _solve_icnf_batch(0, meta["clauses"], [[]], min(120.0, timeout_per_batch), seed, work_dir)
                total_conflicts += ver_res["conflicts"]
                total_decisions += ver_res["decisions"]
                if ver_res["status"] == "UNSAT":
                    branch_reports.append({
                        "c1_pin": c1_pin,
                        "status": "UNSAT",
                        "cube_note": cube_note + "+cadical_verified",
                        "conflicts": ver_res["conflicts"],
                        "wall_sec": ver_res["wall_sec"],
                    })
                    continue
                cubes = []

            if len(cubes) < workers:
                cubes = generate_3level_cubes(meta, c1_pin)
                cube_note = f"3level_fallback(cubes={len(cubes)})"

            # Round-robin interleave cubes into `workers` balanced batches so hard cubes spread evenly
            n_batches = min(workers, len(cubes))
            batches: list[list[list[int]]] = [[] for _ in range(n_batches)]
            for idx, cb in enumerate(cubes):
                batches[idx % n_batches].append(cb)

            print(
                f"[CnC] M={M} u={u} pi={pi_name} c(1)={c1_pin} vars={meta['num_vars']} "
                f"clauses={len(meta['clauses'])} {cube_note} -> {n_batches} inccnf batches",
                flush=True,
            )

            b_status = "UNSAT"
            b_conf = 0
            b_dec = 0
            b_t0 = time.monotonic()
            with concurrent.futures.ThreadPoolExecutor(max_workers=n_batches) as ex:
                futs = [
                    ex.submit(
                        _solve_icnf_batch,
                        bi,
                        meta["clauses"],
                        batches[bi],
                        timeout_per_batch,
                        seed * 100 + bi,
                        work_dir,
                    )
                    for bi in range(n_batches)
                ]
                for fut in concurrent.futures.as_completed(futs):
                    r = fut.result()
                    b_conf += r["conflicts"]
                    b_dec += r["decisions"]
                    if r["status"] == "SAT":
                        col = decode_twisted_model(r["true_vars"], meta)
                        rec = check_and_record_candidate(
                            col,
                            k=6,
                            source=f"cnc_M{M}_u{u}_{pi_name}_c1_{c1_pin}",
                            meta={"M": M, "u": u, "pi": pi_name, "c1_pin": c1_pin},
                        )
                        print(f"[CnC] SAT HIT!! M={M} u={u} pi={pi_name} rec={rec}", flush=True)
                        return {
                            "status": "SAT",
                            "N": N,
                            "M": M,
                            "u": u,
                            "pi": pi_name,
                            "c1_pin": c1_pin,
                            "record": rec,
                            "wall_sec": round(time.monotonic() - t0, 3),
                        }
                    elif r["status"] != "UNSAT":
                        b_status = "TIMEOUT"
                        all_unsat = False

            total_conflicts += b_conf
            total_decisions += b_dec
            br = {
                "c1_pin": c1_pin,
                "status": b_status,
                "cube_note": cube_note,
                "num_cubes": len(cubes),
                "batches": n_batches,
                "conflicts": b_conf,
                "decisions": b_dec,
                "wall_sec": round(time.monotonic() - b_t0, 3),
            }
            branch_reports.append(br)
            print(
                f"[CnC] DONE branch M={M} u={u} pi={pi_name} c(1)={c1_pin}: "
                f"{b_status} conf={b_conf} wall={br['wall_sec']}s",
                flush=True,
            )

    overall = "UNSAT" if (all_unsat and len(branch_reports) == len(wlog_c1s)) else "TIMEOUT"
    return {
        "status": overall,
        "exhaustive_theorem": (overall == "UNSAT"),
        "N": N,
        "M": M,
        "u": u,
        "pi": pi_name,
        "wlog_c1s": wlog_c1s,
        "total_conflicts": total_conflicts,
        "total_decisions": total_decisions,
        "wall_sec": round(time.monotonic() - t0, 3),
        "branches": branch_reports,
    }


def solve_cnf_painless(
    cnf_path: Path,
    cpus: int = 8,
    timeout_sec: float = 1200.0,
    solver_mix: str = "kc",
) -> dict[str, Any]:
    """Run PaInleSS clause-sharing parallel SAT (Kissat+CaDiCaL+Mallob sharing)."""
    if not PAINLESS_BIN.exists():
        raise FileNotFoundError(f"PaInleSS binary missing: {PAINLESS_BIN}")
    t_int = max(1, int(round(timeout_sec)))
    cmd = [
        str(PAINLESS_BIN),
        f"-c={cpus}",
        f"-t={t_int}",
        f"-solver={solver_mix}",
        "-mallob",
        str(cnf_path),
    ]
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd, capture_output=True, text=True, timeout=timeout_sec + 25.0, check=False
        )
        stdout, stderr, rc = proc.stdout, proc.stderr, proc.returncode
    except subprocess.TimeoutExpired as exc:
        stdout = (exc.stdout or b"").decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        stderr = (exc.stderr or b"").decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        rc = -1

    wall = round(time.monotonic() - t0, 3)
    status = "TIMEOUT"
    true_vars: set[int] = set()
    if "\ns SATISFIABLE" in stdout or stdout.startswith("s SATISFIABLE"):
        status = "SAT"
        for line in stdout.splitlines():
            if line.startswith("v ") or line == "v":
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v > 0:
                        true_vars.add(v)
    elif "\ns UNSATISFIABLE" in stdout or stdout.startswith("s UNSATISFIABLE"):
        status = "UNSAT"

    return {
        "status": status,
        "true_vars": true_vars,
        "wall_sec": wall,
        "rc": rc,
        "cpus": cpus,
        "solver_mix": solver_mix,
        "stdout_tail": stdout[-600:],
    }


def build_freeze2_cnf(
    seed_path: Path,
    target_n: int = 539,
    pal_mod: int = 0,
    pair_idx: int = 0,
) -> dict[str, Any]:
    """Build non-modular no-AMO freeze2 CNF (freezing 2 largest clean colors; optional pal folding).

    When seed is 538 and target_n is 539, lifts the 2 largest colors of seed to N=539 (leaving 539 free).
    When pal_mod > 0 (e.g., 541 on 83.3% pal c=1), folds reflection pairs (x, pal_mod-x) for ~936 vars!
    """
    col, _ = load_coloring(seed_path, max_colors=6)
    n_seed = len(col)
    K = 6
    confs = find_schur_conflicts(col)
    bad_colors = {t[3] for t in confs}
    counts = {c: sum(1 for v in col if v == c) for c in range(1, K + 1)}
    clean_colors = sorted([c for c in range(1, K + 1) if c not in bad_colors], key=lambda c: -counts[c])
    if len(clean_colors) < 2:
        clean_colors = sorted(range(1, K + 1), key=lambda c: -counts[c])

    # Enumerate clean color pairs sorted by combined size descending
    pairs = []
    for i in range(len(clean_colors)):
        for j in range(i + 1, len(clean_colors)):
            c1, c2 = clean_colors[i], clean_colors[j]
            pairs.append((counts[c1] + counts[c2], c1, c2))
    pairs.sort(reverse=True)
    _, f1, f2 = pairs[pair_idx % len(pairs)]
    frozen_colors = {f1, f2}

    # Build representative map (either unfolded 1..target_n or pal_mod folded)
    pos_to_rep = [-1] * (target_n + 1)
    reps: list[list[int]] = []
    if pal_mod > 0:
        m3 = pal_mod // 3 if pal_mod % 3 == 0 else -1
        for x in range(1, target_n + 1):
            if pos_to_rep[x] != -1:
                continue
            y = pal_mod - x
            if y == x or y < 1 or y > target_n or x == m3 or y == m3:
                pos_to_rep[x] = len(reps)
                reps.append([x])
            else:
                rid = len(reps)
                pos_to_rep[x] = rid
                pos_to_rep[y] = rid
                reps.append([x, y])
    else:
        for x in range(1, target_n + 1):
            pos_to_rep[x] = x - 1
            reps.append([x])

    # Determine which representatives are frozen to f1 or f2
    fixed_rep_col: dict[int, int] = {}
    for rid, members in enumerate(reps):
        if all(x <= n_seed and col[x - 1] in frozen_colors for x in members):
            cols_m = {col[x - 1] for x in members}
            if len(cols_m) == 1:
                fixed_rep_col[rid] = next(iter(cols_m))

    free_reps = [r for r in range(len(reps)) if r not in fixed_rep_col]
    free_rep_idx = {r: idx for idx, r in enumerate(free_reps)}
    num_vars = len(free_reps) * K

    def var(r: int, c: int) -> int:
        return free_rep_idx[r] * K + c

    # Precompute forbidden colors on free reps from fixed reps
    allowed: dict[int, set[int]] = {r: set(range(1, K + 1)) for r in free_reps}
    clauses_set: set[tuple[int, ...]] = set()

    for x in range(1, target_n // 2 + 1):
        rx = pos_to_rep[x]
        for y in range(x, target_n - x + 1):
            z = x + y
            ry = pos_to_rep[y]
            rz = pos_to_rep[z]
            tri = [rx, ry, rz]
            fx = [fixed_rep_col.get(r) for r in tri]
            fr = [r for r, fc in zip(tri, fx) if fc is None]
            fc_vals = [fc for fc in fx if fc is not None]
            if len(set(fc_vals)) > 1:
                continue
            if len(fr) == 0:
                # All 3 fixed to same color -> UNSAT!
                return {"trivial_unsat": True, "frozen_colors": [f1, f2]}
            if len(fr) == 1:
                # 2 fixed to fc_vals[0], 1 free -> forbid fc_vals[0] on free rep
                allowed[fr[0]].discard(fc_vals[0])
            elif len(fr) == 2:
                if fc_vals:
                    c = fc_vals[0]
                    if fr[0] == fr[1]:
                        allowed[fr[0]].discard(c)
                    else:
                        a, b = sorted((fr[0], fr[1]))
                        clauses_set.add((-var(a, c), -var(b, c)))
                else:
                    # Impossible since len(tri)==3
                    pass
            else:
                # All 3 free
                uniq = sorted(set(fr))
                for c in range(1, K + 1):
                    if len(uniq) == 1:
                        allowed[uniq[0]].discard(c)
                    else:
                        clauses_set.add(tuple(-var(r, c) for r in uniq))

    clauses: list[list[int]] = []
    for r in free_reps:
        al = sorted(allowed[r])
        if not al:
            return {"trivial_unsat": True, "frozen_colors": [f1, f2]}
        clauses.append([var(r, c) for c in al])
        for c in range(1, K + 1):
            if c not in allowed[r]:
                clauses.append([-var(r, c)])
    clauses.extend(list(cl) for cl in sorted(clauses_set))

    return {
        "trivial_unsat": False,
        "N": target_n,
        "K": K,
        "pal_mod": pal_mod,
        "frozen_colors": [f1, f2],
        "num_free_reps": len(free_reps),
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "clauses": clauses,
        "pos_to_rep": pos_to_rep,
        "fixed_rep_col": fixed_rep_col,
        "free_rep_idx": free_rep_idx,
    }


def decode_freeze2_model(true_vars: set[int], meta: dict[str, Any]) -> list[int]:
    N = meta["N"]
    K = meta["K"]
    pos_to_rep = meta["pos_to_rep"]
    fixed_rep_col = meta["fixed_rep_col"]
    free_rep_idx = meta["free_rep_idx"]
    coloring = []
    for x in range(1, N + 1):
        r = pos_to_rep[x]
        if r in fixed_rep_col:
            coloring.append(fixed_rep_col[r])
        else:
            base = free_rep_idx[r] * K
            chosen = None
            for c in range(1, K + 1):
                if (base + c) in true_vars:
                    chosen = c
                    break
            if chosen is None:
                raise RuntimeError(f"Uncolored rep {r} at pos {x}")
            coloring.append(chosen)
    return coloring


def run_painless_freeze2(
    seed_path: Path,
    target_n: int = 539,
    pal_mod: int = 0,
    pair_idx: int = 0,
    cpus: int = 8,
    timeout_sec: float = 1200.0,
    solver_mix: str = "kc",
) -> dict[str, Any]:
    meta = build_freeze2_cnf(seed_path, target_n=target_n, pal_mod=pal_mod, pair_idx=pair_idx)
    if meta.get("trivial_unsat"):
        return {"status": "UNSAT", "reason": "trivial_frozen_conflict", "seed": str(seed_path)}
    print(
        f"[PaInleSS] seed={seed_path.name} N={target_n} pal={pal_mod} pair={pair_idx} "
        f"frozen={meta['frozen_colors']} vars={meta['num_vars']} clauses={meta['num_clauses']} "
        f"cpus={cpus} mix={solver_mix} t={timeout_sec}s",
        flush=True,
    )
    with tempfile.TemporaryDirectory(prefix="painless_f2_") as td:
        cnf_path = Path(td) / "target.cnf"
        write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])
        res = solve_cnf_painless(cnf_path, cpus=cpus, timeout_sec=timeout_sec, solver_mix=solver_mix)
        out = {
            "status": res["status"],
            "seed": seed_path.name,
            "N": target_n,
            "pal_mod": pal_mod,
            "pair_idx": pair_idx,
            "frozen_colors": meta["frozen_colors"],
            "num_vars": meta["num_vars"],
            "num_clauses": meta["num_clauses"],
            "cpus": cpus,
            "wall_sec": res["wall_sec"],
        }
        if res["status"] == "SAT":
            col = decode_freeze2_model(res["true_vars"], meta)
            rec = check_and_record_candidate(
                col,
                k=6,
                source=f"painless_f2_{seed_path.stem}_pal{pal_mod}_p{pair_idx}",
                meta=out,
            )
            out["record"] = rec
            print(f"[PaInleSS] SAT HIT!! {rec}", flush=True)
        else:
            print(
                f"[PaInleSS] DONE {seed_path.name} pal={pal_mod} p={pair_idx}: "
                f"{res['status']} wall={res['wall_sec']}s",
                flush=True,
            )
        return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Front 1: CnC (march_cu+CaDiCaL inccnf) & PaInleSS")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_cnc = sub.add_parser("cnc")
    p_cnc.add_argument("--n", type=int, default=539)
    p_cnc.add_argument("--M", type=int, required=True)
    p_cnc.add_argument("--u", type=int, required=True)
    p_cnc.add_argument("--pi", required=True)
    p_cnc.add_argument("--workers", type=int, default=8)
    p_cnc.add_argument("--timeout", type=float, default=900.0)
    p_cnc.add_argument("--seed", type=int, default=1)
    p_cnc.add_argument("--out-json", type=str, default="")

    p_pl = sub.add_parser("painless_f2")
    p_pl.add_argument("--seed-file", required=True)
    p_pl.add_argument("--n", type=int, default=539)
    p_pl.add_argument("--pal-mod", type=int, default=0)
    p_pl.add_argument("--pair-idx", type=int, default=0)
    p_pl.add_argument("--cpus", type=int, default=8)
    p_pl.add_argument("--timeout", type=float, default=1200.0)
    p_pl.add_argument("--mix", type=str, default="kc")
    p_pl.add_argument("--out-json", type=str, default="")

    args = ap.parse_args()
    if args.cmd == "cnc":
        res = run_cnc_twisted(
            args.n, args.M, args.u, args.pi,
            workers=args.workers, timeout_per_batch=args.timeout, seed=args.seed,
        )
    else:
        res = run_painless_freeze2(
            Path(args.seed_file), target_n=args.n, pal_mod=args.pal_mod,
            pair_idx=args.pair_idx, cpus=args.cpus, timeout_sec=args.timeout, solver_mix=args.mix,
        )
    if args.out_json:
        p = Path(args.out_json)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(res, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
