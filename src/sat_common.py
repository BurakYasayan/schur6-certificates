#!/usr/bin/env python3
"""Shared utilities for structural SAT (sat_frame.py) and LNS-SAT (lns_repair.py).

Handles:
- Project paths (kissat, cadical, verify.py, verify, checkpoints/)
- Loading and saving .txt / .json Schur colorings
- Exact Schur conflict detection (including 2x = z) via NumPy
- Sinz sequential counter cardinality constraints (atmost / atleast)
- DIMACS CNF writing and solver execution (kissat, cadical, pysat subprocess)
- Mandatory double-verification via both src/verify.py and src/verify
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable, Iterable, Sequence

import numpy as np

PROJECT_ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = PROJECT_ROOT / "src"
TOOLS_DIR = PROJECT_ROOT / "tools"
CHECKPOINTS_DIR = PROJECT_ROOT / "checkpoints"

def _resolve_tool(preferred: Path, fallback_name: str) -> Path:
    if preferred.exists():
        return preferred
    found = shutil.which(fallback_name)
    return Path(found) if found else preferred


KISSAT_BIN = _resolve_tool(TOOLS_DIR / "kissat" / "build" / "kissat", "kissat")
CADICAL_BIN = _resolve_tool(TOOLS_DIR / "cadical" / "build" / "cadical", "cadical")
VERIFY_PY = SRC_DIR / "verify.py"
VERIFY_C = SRC_DIR / "verify"
VENV_PYTHON = PROJECT_ROOT / ".venv" / "bin" / "python"


def _is_strict_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def load_coloring(
    path: Path | str,
    max_colors: int | None = None,
    expected_n: int | None = None,
) -> tuple[list[int], dict[str, Any]]:
    """Load a 1-indexed Schur coloring from .txt or .json file.

    Supports JSON {'coloring': [...]} or {'classes': [[...], ...]} and
    space/comma/newline separated ints or contiguous digit strings in .txt.
    """
    p = Path(path)
    raw = p.read_text(encoding="utf-8")
    stripped = raw.lstrip()
    meta: dict[str, Any] = {}

    if p.suffix.lower() == ".json" or stripped.startswith("{"):
        data = json.loads(raw)
        if not isinstance(data, dict):
            raise ValueError(f"{p}: JSON root must be an object")
        meta = {k: v for k, v in data.items() if k not in ("coloring", "classes")}

        if "coloring" in data:
            col_raw = data["coloring"]
            if not isinstance(col_raw, list) or not col_raw:
                raise ValueError(f"{p}: JSON 'coloring' must be a non-empty list")
            for idx, val in enumerate(col_raw):
                if not _is_strict_int(val):
                    raise ValueError(f"{p}: non-int at coloring[{idx}]: {val!r}")
            coloring = list(col_raw)
        elif "classes" in data:
            classes = data["classes"]
            if not isinstance(classes, list) or not classes:
                raise ValueError(f"{p}: JSON 'classes' must be a non-empty list")
            elem_map: dict[int, int] = {}
            max_elem = 0
            for c_idx, cls in enumerate(classes, start=1):
                for item in cls:
                    if not _is_strict_int(item) or item < 1:
                        raise ValueError(f"{p}: invalid class item {item!r}")
                    if item in elem_map:
                        raise ValueError(f"{p}: duplicate element {item}")
                    elem_map[item] = c_idx
                    if item > max_elem:
                        max_elem = item
            n_val = data.get("N", max_elem)
            coloring = [elem_map[i] for i in range(1, n_val + 1)]
        else:
            raise ValueError(f"{p}: JSON missing 'coloring' or 'classes'")

        if "N" in data and len(coloring) != data["N"]:
            raise ValueError(f"{p}: N={data['N']} mismatches len={len(coloring)}")
        if "colors" in data and _is_strict_int(data["colors"]):
            meta["colors"] = data["colors"]
    else:
        tokens = [tok for tok in re.split(r"[\s,]+", raw.strip()) if tok]
        if not tokens:
            raise ValueError(f"{p}: empty file")
        if len(tokens) == 1 and len(tokens[0]) > 1 and tokens[0].isdigit():
            coloring = [int(ch) for ch in tokens[0]]
        else:
            coloring = [int(tok) for tok in tokens]

    n = len(coloring)
    if expected_n is not None and n != expected_n:
        raise ValueError(f"{p}: expected N={expected_n}, got N={n}")

    k_limit = max_colors
    if k_limit is not None:
        for i, col in enumerate(coloring, start=1):
            if col < 1 or col > k_limit:
                raise ValueError(f"{p}: color {col} at pos {i} not in 1..{k_limit}")
    else:
        min_c = min(coloring)
        if min_c < 1:
            raise ValueError(f"{p}: invalid color {min_c} < 1")

    return coloring, meta


def infer_colors(coloring: Sequence[int], explicit_k: int | None = None, meta: dict[str, Any] | None = None) -> int:
    """Infer K from explicit value, metadata, or max(coloring)."""
    if explicit_k is not None:
        return explicit_k
    if meta and _is_strict_int(meta.get("colors")):
        return max(int(meta["colors"]), max(coloring))
    return max(coloring)


def find_schur_conflicts(
    coloring: Sequence[int],
    sumfree_mod: int = 0,
) -> list[tuple[int, int, int, int]]:
    """Find all monochromatic Schur triples (x, y, z, color) with 1 <= x <= y.

    Standard Schur checks x + y <= N (including x == y, i.e., 2x = z).
    If sumfree_mod > 0 (say M), also checks wraparound x + y > M with z = (x + y) % M in 1..N.
    """
    n = len(coloring)
    arr = np.asarray(coloring, dtype=np.int32)
    conflicts: list[tuple[int, int, int, int]] = []

    for x in range(1, n // 2 + 1):
        cx = int(arr[x - 1])
        y_slice = arr[x - 1 : n - x]
        z_slice = arr[2 * x - 1 : n]
        hits = np.flatnonzero((y_slice == cx) & (z_slice == cx))
        if hits.size:
            for offset in hits.tolist():
                y = x + offset
                conflicts.append((x, y, x + y, cx))

    if sumfree_mod > 0:
        m = sumfree_mod
        for x in range(1, n + 1):
            cx = int(arr[x - 1])
            ys = np.arange(x, n + 1, dtype=np.int32)
            sums = x + ys
            zs = sums % m
            mask = (sums > n) & (zs >= 1) & (zs <= n)
            if not np.any(mask):
                continue
            ys_m = ys[mask]
            zs_m = zs[mask]
            hits = np.flatnonzero((arr[ys_m - 1] == cx) & (arr[zs_m - 1] == cx))
            if hits.size:
                for idx in hits.tolist():
                    conflicts.append((x, int(ys_m[idx]), int(zs_m[idx]), cx))

    return conflicts


def count_pal_breaks(coloring: Sequence[int], pal_mod: int) -> tuple[int, int]:
    """Return (breaking_pairs, total_pairs) for reflection x <-> pal_mod - x."""
    n = len(coloring)
    if pal_mod <= 0:
        return 0, 0
    breaks = 0
    total = 0
    for x in range(1, n + 1):
        y = pal_mod - x
        if x < y <= n:
            total += 1
            if coloring[x - 1] != coloring[y - 1]:
                breaks += 1
    return breaks, total


def hamming_distance(a: Sequence[int], b: Sequence[int]) -> int:
    """Compute Hamming distance between two equal-length colorings."""
    if len(a) != len(b):
        raise ValueError(f"Length mismatch: {len(a)} vs {len(b)}")
    return sum(1 for x, y in zip(a, b) if x != y)


def encode_sinz_atmost(
    lits: Sequence[int],
    k: int,
    alloc_var: Callable[[], int],
) -> list[list[int]]:
    """Encode sum(lits) <= k using Sinz (2005) sequential counter.

    Returns list of CNF clauses. Complexity: O(len(lits) * k).
    """
    n = len(lits)
    if k < 0:
        # Impossible cardinality bound: emit empty clause.
        return [[]]
    if k == 0:
        return [[-lit] for lit in lits]
    if n <= k:
        return []

    # s[i][j] for 0 <= i < n - 1, 0 <= j < k represents sum(lits[0..i]) >= j+1.
    s = [[alloc_var() for _ in range(k)] for _ in range(n - 1)]
    clauses: list[list[int]] = []

    # i = 0
    clauses.append([-lits[0], s[0][0]])
    for j in range(1, k):
        clauses.append([-s[0][j]])

    # 1 <= i < n - 1
    for i in range(1, n - 1):
        clauses.append([-lits[i], s[i][0]])
        clauses.append([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            clauses.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
            clauses.append([-s[i - 1][j], s[i][j]])
        clauses.append([-lits[i], -s[i - 1][k - 1]])

    # i = n - 1
    clauses.append([-lits[n - 1], -s[n - 2][k - 1]])
    return clauses


def encode_sinz_atleast(
    lits: Sequence[int],
    k_min: int,
    alloc_var: Callable[[], int],
) -> list[list[int]]:
    """Encode sum(lits) >= k_min via sum(-lit) <= len(lits) - k_min."""
    n = len(lits)
    if k_min <= 0:
        return []
    if k_min > n:
        return [[]]
    return encode_sinz_atmost([-lit for lit in lits], n - k_min, alloc_var)


def write_dimacs(path: Path, num_vars: int, clauses: Iterable[Sequence[int]]) -> int:
    """Write clauses to DIMACS CNF file cleanly and return exact clause count."""
    clause_lines: list[str] = []
    count = 0
    for cl in clauses:
        clause_lines.append(" ".join(str(lit) for lit in cl) + " 0\n")
        count += 1

    with path.open("w", encoding="utf-8") as fh:
        fh.write(f"p cnf {num_vars} {count}\n")
        fh.writelines(clause_lines)
    return count


def _parse_solver_stats(stdout: str, stderr: str) -> dict[str, Any]:
    """Extract standard Kissat / CaDiCaL statistics from solver output."""
    text = stdout + "\n" + stderr
    stats: dict[str, Any] = {
        "decisions": None,
        "conflicts": None,
        "propagations": None,
        "solver_time_sec": None,
    }

    patterns = {
        "conflicts": re.compile(r"^c\s+conflicts:\s+(\d+)", re.MULTILINE),
        "decisions": re.compile(r"^c\s+decisions:\s+(\d+)", re.MULTILINE),
        "propagations": re.compile(r"^c\s+propagations:\s+(\d+)", re.MULTILINE),
    }
    for key, pat in patterns.items():
        m = pat.search(text)
        if m:
            stats[key] = int(m.group(1))

    m_time = re.search(
        r"^c\s+(?:process-time|total real time since initialization):\s+([0-9.]+)\s+seconds",
        text,
        re.MULTILINE,
    )
    if m_time:
        stats["solver_time_sec"] = float(m_time.group(1))

    return stats


def _parse_dimacs_model(stdout: str) -> set[int]:
    """Extract positive assigned variables from DIMACS 'v ...' lines."""
    true_vars: set[int] = set()
    for line in stdout.splitlines():
        if line.startswith("v ") or line == "v":
            for tok in line.split()[1:]:
                lit = int(tok)
                if lit > 0:
                    true_vars.add(lit)
    return true_vars


def _run_pysat_subprocess(
    solver_name: str,
    cnf_path: Path,
    timeout_sec: float,
    seed: int,
) -> dict[str, Any]:
    """Run a python-sat solver in a clean isolated subprocess with hard timeout."""
    py_exe = str(VENV_PYTHON) if VENV_PYTHON.exists() else sys.executable
    runner_code = """
import json, sys, threading
from pysat.formula import CNF
from pysat.solvers import Solver

solver_name = sys.argv[1]
cnf_path = sys.argv[2]
timeout_s = float(sys.argv[3])
seed = int(sys.argv[4])

cnf = CNF(from_file=cnf_path)
with Solver(name=solver_name, bootstrap_with=cnf.clauses) as s:
    if solver_name.startswith("cadical"):
        try:
            s.configure({"seed": seed % 2000000000})
        except Exception:
            pass
    timer = threading.Timer(timeout_s, s.interrupt)
    timer.daemon = True
    timer.start()
    try:
        res = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    stats = s.accum_stats() if hasattr(s, "accum_stats") else {}
    model = [x for x in (s.get_model() or []) if x > 0] if res is True else []
    print(json.dumps({"res": res, "stats": stats, "true_vars": model}))
"""
    t0 = time.monotonic()
    hard_grace = min(5.0, max(1.0, 0.25 * timeout_sec))
    try:
        proc = subprocess.run(
            [py_exe, "-c", runner_code, solver_name, str(cnf_path), str(timeout_sec), str(seed)],
            capture_output=True,
            text=True,
            timeout=timeout_sec + hard_grace,
            check=False,
        )
    except subprocess.TimeoutExpired:
        wall = time.monotonic() - t0
        return {
            "status": "TIMEOUT",
            "true_vars": set(),
            "decisions": None,
            "conflicts": None,
            "propagations": None,
            "wall_time_sec": wall,
            "solver_time_sec": wall,
            "rc": -1,
            "solver": solver_name,
        }

    wall = time.monotonic() - t0
    if proc.returncode != 0 or not proc.stdout.strip():
        raise RuntimeError(
            f"PySAT {solver_name} failed rc={proc.returncode}: {proc.stderr.strip()}"
        )
    payload = json.loads(proc.stdout.strip().splitlines()[-1])
    res = payload["res"]
    st = payload.get("stats") or {}
    status = "SAT" if res is True else ("UNSAT" if res is False else "TIMEOUT")
    return {
        "status": status,
        "true_vars": set(payload.get("true_vars") or []),
        "decisions": st.get("decisions"),
        "conflicts": st.get("conflicts"),
        "propagations": st.get("propagations"),
        "wall_time_sec": wall,
        "solver_time_sec": wall,
        "rc": proc.returncode,
        "solver": solver_name,
    }


def solve_cnf_file(
    cnf_path: Path,
    solver: str = "kissat",
    timeout_sec: float = 30.0,
    seed: int = 1,
) -> dict[str, Any]:
    """Run kissat, cadical, or a PySAT solver on a DIMACS CNF file.

    Always enforces Python subprocess.run(..., timeout=...) as a hard brake.
    """
    if solver in ("cadical195", "cadical300", "kissat404"):
        return _run_pysat_subprocess(solver, cnf_path, timeout_sec, seed)

    t_int = max(1, int(round(timeout_sec)))
    if solver in ("kissat", "kissat_sat"):
        if not KISSAT_BIN.exists():
            raise FileNotFoundError(f"kissat binary not found: {KISSAT_BIN}")
        cmd = [str(KISSAT_BIN)]
        if solver == "kissat_sat":
            cmd.append("--sat")
        cmd.extend([
            f"--time={t_int}",
            f"--seed={abs(int(seed))}",
            str(cnf_path),
        ])
    elif solver in ("cadical", "cadical_sat"):
        if not CADICAL_BIN.exists():
            raise FileNotFoundError(f"cadical binary not found: {CADICAL_BIN}")
        cmd = [str(CADICAL_BIN)]
        if solver == "cadical_sat":
            cmd.append("--sat")
        cmd.extend([
            "-t",
            str(t_int),
            "--realtime=true",
            f"--seed={abs(int(seed)) % 2000000000}",
            str(cnf_path),
        ])
    else:
        raise ValueError(f"Unsupported solver: {solver}")

    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_sec + 15.0,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        wall = time.monotonic() - t0
        out = (exc.stdout or b"").decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = (exc.stderr or b"").decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        stats = _parse_solver_stats(out, err)
        stats.update(
            {
                "status": "TIMEOUT",
                "true_vars": set(),
                "wall_time_sec": wall,
                "rc": -1,
                "solver": solver,
            }
        )
        return stats

    wall = time.monotonic() - t0
    stats = _parse_solver_stats(proc.stdout, proc.stderr)
    rc = proc.returncode

    if rc == 10 or "\ns SATISFIABLE" in proc.stdout or proc.stdout.startswith("s SATISFIABLE"):
        status = "SAT"
        true_vars = _parse_dimacs_model(proc.stdout)
    elif rc == 20 or "\ns UNSATISFIABLE" in proc.stdout or proc.stdout.startswith("s UNSATISFIABLE"):
        status = "UNSAT"
        true_vars = set()
    elif rc == 0 or "\ns UNKNOWN" in proc.stdout or "TIME LIMIT" in proc.stdout:
        status = "TIMEOUT"
        true_vars = set()
    else:
        raise RuntimeError(
            f"{solver} returned unexpected rc={rc}\nstderr={proc.stderr[:500]}\nstdout_tail={proc.stdout[-500:]}"
        )

    stats.update(
        {
            "status": status,
            "true_vars": true_vars,
            "wall_time_sec": wall,
            "rc": rc,
            "solver": solver,
        }
    )
    return stats


def solve_clauses(
    num_vars: int,
    clauses: Iterable[Sequence[int]],
    solver: str = "kissat",
    timeout_sec: float = 30.0,
    seed: int = 1,
    keep_cnf_path: Path | None = None,
) -> dict[str, Any]:
    """Write clauses to DIMACS CNF (temp or keep_cnf_path) and solve."""
    if keep_cnf_path is not None:
        keep_cnf_path.parent.mkdir(parents=True, exist_ok=True)
        n_clauses = write_dimacs(keep_cnf_path, num_vars, clauses)
        res = solve_cnf_file(keep_cnf_path, solver=solver, timeout_sec=timeout_sec, seed=seed)
        res["num_vars"] = num_vars
        res["num_clauses"] = n_clauses
        res["cnf_path"] = str(keep_cnf_path)
        return res

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".cnf", prefix="schur_sat_", delete=False
    ) as tf:
        tmp_path = Path(tf.name)
    try:
        n_clauses = write_dimacs(tmp_path, num_vars, clauses)
        res = solve_cnf_file(tmp_path, solver=solver, timeout_sec=timeout_sec, seed=seed)
        res["num_vars"] = num_vars
        res["num_clauses"] = n_clauses
        return res
    finally:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass


def double_verify(
    path: Path | str,
    expected_n: int,
    max_colors: int,
    count_all: bool = True,
    timeout: float = 30.0,
) -> dict[str, Any]:
    """Run BOTH src/verify.py and src/verify on a coloring file."""
    p = str(path)
    py_exe = str(VENV_PYTHON) if VENV_PYTHON.exists() else sys.executable
    extra = ["--count-all"] if count_all else []

    cmd_py = [
        py_exe,
        str(VERIFY_PY),
        p,
        "--max-colors",
        str(max_colors),
        "--expected-n",
        str(expected_n),
        *extra,
    ]
    cmd_c = [
        str(VERIFY_C),
        p,
        "--max-colors",
        str(max_colors),
        "--expected-n",
        str(expected_n),
        *extra,
    ]

    r_py = subprocess.run(cmd_py, capture_output=True, text=True, timeout=timeout, check=False)
    r_c = subprocess.run(cmd_c, capture_output=True, text=True, timeout=timeout, check=False)

    return {
        "ok": r_py.returncode == 0 and r_c.returncode == 0,
        "rc_py": r_py.returncode,
        "rc_c": r_c.returncode,
        "out_py": r_py.stdout.strip() or r_py.stderr.strip(),
        "out_c": r_c.stdout.strip() or r_c.stderr.strip(),
    }


def save_coloring_checkpoint(
    out_prefix: Path | str,
    coloring: Sequence[int],
    k: int,
    conflicts: int,
    meta: dict[str, Any] | None = None,
    verify_if_zero: bool = True,
) -> dict[str, Any]:
    """Save coloring to <out_prefix>.txt and <out_prefix>.json and optionally double-verify."""
    prefix = Path(out_prefix)
    prefix.parent.mkdir(parents=True, exist_ok=True)
    txt_path = prefix.with_suffix(".txt")
    json_path = prefix.with_suffix(".json")
    n = len(coloring)

    col_list = [int(c) for c in coloring]
    txt_path.write_text(" ".join(str(c) for c in col_list) + "\n", encoding="utf-8")

    payload: dict[str, Any] = {
        "N": n,
        "colors": int(k),
        "conflicts": int(conflicts),
        "coloring": col_list,
        "timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    if meta:
        for mk, mv in meta.items():
            if mk not in payload:
                payload[mk] = mv
    json_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    result: dict[str, Any] = {
        "txt_path": str(txt_path),
        "json_path": str(json_path),
    }
    if verify_if_zero:
        ver_txt = double_verify(txt_path, expected_n=n, max_colors=k, count_all=True)
        ver_json = double_verify(json_path, expected_n=n, max_colors=k, count_all=True)
        result["verify_txt"] = ver_txt
        result["verify_json"] = ver_json
        result["verified_ok"] = bool(ver_txt["ok"] and ver_json["ok"])
        if conflicts == 0 and not result["verified_ok"]:
            raise RuntimeError(
                f"CRITICAL: Saved 0-conflict coloring failed double-verify!\n"
                f"txt={ver_txt}\njson={ver_json}"
            )
    return result
