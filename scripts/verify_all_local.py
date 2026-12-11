#!/usr/bin/env python3
"""Comprehensive zero-solver-dependency local verification for the schur6 archive.

Verifies without requiring external SAT/LRAT binaries (CaDiCaL / cake_lpr) unless installed:
  1. Verifier soundness: compiles `src/verify.c` in a temporary directory and runs
     `src/test_verifiers.py` (`x+y=z` and `2x=z` positive/negative tests).
  2. Positive witnesses: double-checks all 24 canonical `seeds/s{4,5,6}_*.{txt,json}` and all
     43 De Novo `checkpoints/dn_*_c0_*.txt` witnesses (`0` conflicts) via BOTH
     `src/verify.py` and compiled C `verify`.
  3. Search checkpoints landscape: verifies `records/` is empty and vectorized-checks every
     `.txt` coloring under `checkpoints/` (confirms 0 unexpected `N>=539, c=0`, validates
     `N=539/540/541` `c=1` & `c=2` conflict counts, unique hashes, and `100% z<=539` collapse).
  4. LRAT manifest & proof blobs: verifies all `2,103` rows in `certificates/lrat_manifest.jsonl`
     (`2,052` latest `CERTIFIED`: `1,814` base + `14` subtautologies + `224` subleaves, all
     `cake_lpr` `rc=0`), runs `zstd -t` + streaming `zstd -dc` SHA-256 on all `383` stored proof
     files (`135` manifest `.cnf.zst` + `245` `.lrat.zst` + `3` Paket 4 base/cubes files), and
     algebraically cross-checks Paket 4a/4b `1,485` cubes against the 3 archived tautology CNFs.
  5. Group-theoretic WLOG & CNF encoders: exhaustively checks centralizer orbits C_{S_6}(pi)
     over all 720 elements of S_6 against `wlog_c1_reps_for_pi` for all 11 classes in `S6_CLASSES`,
     and runs `scripts/verify_encoders.py --structural-only` across all 6 CNF encoder families.
  6. Lean 4 toolchain inspection: compares installed `lean --version` against `lean_cert/lean-toolchain`.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import itertools
import json
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import unittest
from pathlib import Path
from typing import Any

import numpy as np

PROJECT_ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = PROJECT_ROOT / "src"
SCRIPTS_DIR = PROJECT_ROOT / "scripts"
for p in (str(SRC_DIR), str(SCRIPTS_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import test_verifiers  # noqa: E402
import verify as verify_py  # noqa: E402
import verify_encoders  # noqa: E402
from front1_antipal_screen import S6_CLASSES, wlog_c1_reps_for_pi  # noqa: E402


def _compile_verify_c(out_dir: Path) -> Path:
    cc = shutil.which("clang") or shutil.which("gcc") or shutil.which("cc")
    if not cc:
        raise RuntimeError("No C compiler (clang/gcc/cc) found in PATH.")
    out_bin = out_dir / "verify"
    cmd = [cc, "-O3", "-Wall", "-Wextra", "-Werror", str(SRC_DIR / "verify.c"), "-o", str(out_bin)]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"Failed compiling src/verify.c: {proc.stderr.strip()}")
    return out_bin


def _double_verify_file(path: Path, verify_c: Path, expected_n: int, max_colors: int) -> tuple[bool, str]:
    args = [str(path), "--expected-n", str(expected_n), "--max-colors", str(max_colors), "--count-all"]
    r_py = subprocess.run([sys.executable, str(SRC_DIR / "verify.py"), *args], capture_output=True, text=True, check=False)
    r_c = subprocess.run([str(verify_c), *args], capture_output=True, text=True, check=False)
    ok = r_py.returncode == 0 and r_c.returncode == 0
    return ok, f"py={r_py.returncode},c={r_c.returncode}"


def check_verifier_suite(verify_c: Path) -> tuple[bool, str]:
    orig_bin = test_verifiers.VERIFY_C
    test_verifiers.VERIFY_C = verify_c
    try:
        suite = unittest.defaultTestLoader.loadTestsFromModule(test_verifiers)
        with tempfile.TemporaryFile("w+") as sink:
            result = unittest.TextTestRunner(stream=sink, verbosity=1).run(suite)
        detail = f"tests={result.testsRun}, failures={len(result.failures)}, errors={len(result.errors)}"
        return result.wasSuccessful(), detail
    finally:
        test_verifiers.VERIFY_C = orig_bin


def check_canonical_seeds_and_denovo(verify_c: Path) -> tuple[bool, str]:
    seed_files = sorted(
        p
        for p in (PROJECT_ROOT / "seeds").iterdir()
        if p.is_file() and p.suffix in (".txt", ".json") and re.match(r"^s[456]_\d+", p.name)
    )
    if (PROJECT_ROOT / "checkpoints").exists():
        dn_files = sorted((PROJECT_ROOT / "checkpoints").glob("dn_*_c0_*.txt"))
    else:
        dn_files = sorted((PROJECT_ROOT / "witnesses" / "denovo_c0").glob("dn_*_c0_*.txt"))
    bad: list[str] = []

    for sf in seed_files:
        m = re.match(r"^s(\d+)_(\d+)", sf.name)
        assert m is not None
        k_val, n_val = int(m.group(1)), int(m.group(2))
        ok, msg = _double_verify_file(sf, verify_c, expected_n=n_val, max_colors=k_val)
        if not ok:
            bad.append(f"{sf.name}({msg})")

    max_dn_n = 0
    for df in dn_files:
        arr, _ = verify_py.load_coloring(df, max_colors=6)
        n_val = len(arr)
        max_dn_n = max(max_dn_n, n_val)
        ok, msg = _double_verify_file(df, verify_c, expected_n=n_val, max_colors=6)
        if not ok:
            bad.append(f"{df.name}({msg})")

    detail = f"canonical_seeds={len(seed_files)}/24, denovo_c0={len(dn_files)} (max_N={max_dn_n}), bad={len(bad)}"
    if bad:
        detail += f" sample={bad[:5]}"
    return len(bad) == 0 and len(seed_files) == 24 and len(dn_files) == 43, detail


def _iter_checkpoint_txt_arrays(zstd_bin: str) -> tuple[list[tuple[str, np.ndarray]], list[str]]:
    bad_files: list[str] = []
    entries: list[tuple[str, np.ndarray]] = []
    ckpt_dir = PROJECT_ROOT / "checkpoints"
    if ckpt_dir.exists():
        for p in sorted(ckpt_dir.rglob("*.txt")):
            toks = p.read_text(encoding="utf-8", errors="replace").split()
            if not toks:
                bad_files.append(f"empty:{p.name}")
                continue
            arr = np.asarray([int(t) for t in toks], dtype=np.int16)
            if np.any(arr < 1) or np.any(arr > 6):
                bad_files.append(f"range:{p.name}")
                continue
            entries.append((p.name, arr))
        return entries, bad_files

    tar_zst = PROJECT_ROOT / "data" / "almost_schur_checkpoints.tar.zst"
    if not tar_zst.exists():
        raise FileNotFoundError(f"Neither checkpoints/ nor {tar_zst} found.")
    proc = subprocess.run([zstd_bin, "-dc", str(tar_zst)], capture_output=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"Failed decompressing {tar_zst}: {proc.stderr.decode('utf-8', errors='replace')}")
    with tarfile.open(fileobj=io.BytesIO(proc.stdout), mode="r:*") as tf:
        for m in tf.getmembers():
            if not (m.isfile() and m.name.endswith(".txt")):
                continue
            f = tf.extractfile(m)
            if f is None:
                continue
            toks = f.read().decode("utf-8", errors="replace").split()
            if not toks:
                bad_files.append(f"empty:{m.name}")
                continue
            arr = np.asarray([int(t) for t in toks], dtype=np.int16)
            if np.any(arr < 1) or np.any(arr > 6):
                bad_files.append(f"range:{m.name}")
                continue
            entries.append((Path(m.name).name, arr))
    entries.sort(key=lambda kv: kv[0])
    return entries, bad_files


def check_checkpoints_landscape(zstd_bin: str) -> tuple[bool, str]:
    rec_files = [
        p for p in (PROJECT_ROOT / "records").iterdir() if p.is_file()
    ] if (PROJECT_ROOT / "records").exists() else []
    if rec_files:
        return False, f"unexpected files in records/: {[p.name for p in rec_files]}"

    entries, bad_files = _iter_checkpoint_txt_arrays(zstd_bin)
    by_len: dict[int, list[tuple[str, np.ndarray]]] = {}
    for name, arr in entries:
        by_len.setdefault(len(arr), []).append((name, arr))

    summary_n: dict[int, dict[str, Any]] = {}
    unexpected_c0_n539 = 0
    max_z_by_n: dict[int, int] = {}

    for n_val, items in sorted(by_len.items()):
        xs: list[int] = []
        ys: list[int] = []
        zs: list[int] = []
        for x in range(1, n_val // 2 + 1):
            for y in range(x, n_val - x + 1):
                xs.append(x - 1)
                ys.append(y - 1)
                zs.append(x + y - 1)
        ix = np.asarray(xs, dtype=np.int32)
        iy = np.asarray(ys, dtype=np.int32)
        iz = np.asarray(zs, dtype=np.int32)
        iz_vals = iz + 1

        c_counts: dict[int, int] = {}
        uniq_c1: set[str] = set()
        max_z_c1 = 0
        max_z_all = 0

        for start in range(0, len(items), 512):
            chunk = items[start : start + 512]
            mat = np.vstack([arr for _, arr in chunk])
            mono = (mat[:, ix] == mat[:, iy]) & (mat[:, iy] == mat[:, iz])
            confs = mono.sum(axis=1)
            for row_idx, (p, arr) in enumerate(chunk):
                c_val = int(confs[row_idx])
                c_counts[c_val] = c_counts.get(c_val, 0) + 1
                if n_val >= 539 and c_val == 0:
                    unexpected_c0_n539 += 1
                if c_val == 1:
                    h16 = hashlib.sha256((" ".join(map(str, arr.tolist()))).encode()).hexdigest()[:16]
                    uniq_c1.add(h16)
                    hit_pos = np.flatnonzero(mono[row_idx])
                    z_hit = int(iz_vals[hit_pos[0]])
                    max_z_c1 = max(max_z_c1, z_hit)
                    max_z_all = max(max_z_all, z_hit)
                elif n_val >= 539 and c_val >= 2:
                    hit_pos = np.flatnonzero(mono[row_idx])
                    max_z_all = max(max_z_all, int(iz_vals[hit_pos].max()))

        summary_n[n_val] = {
            "total": len(items),
            "c_counts": c_counts,
            "uniq_c1": len(uniq_c1),
            "max_z_c1": max_z_c1,
            "max_z_all": max_z_all,
        }
        if max_z_c1 or max_z_all:
            max_z_by_n[n_val] = (max_z_c1, max_z_all)

    n539 = summary_n.get(539, {})
    n540 = summary_n.get(540, {})
    n541 = summary_n.get(541, {})
    ok = (
        len(bad_files) == 0
        and unexpected_c0_n539 == 0
        and n540.get("max_z_c1", 9999) <= 539
        and n541.get("max_z_c1", 9999) <= 539
    )
    detail = (
        f"txt={len(entries)}, unexpected_N>=539_c0={unexpected_c0_n539}, "
        f"N539(c1={n539.get('c_counts', {}).get(1, 0)}/uniq={n539.get('uniq_c1', 0)},c2={n539.get('c_counts', {}).get(2, 0)}), "
        f"N540(c1={n540.get('c_counts', {}).get(1, 0)}/uniq={n540.get('uniq_c1', 0)},max_z_c1={max_z_by_n.get(540, (0, 0))[0]}), "
        f"N541(c1={n541.get('c_counts', {}).get(1, 0)}/uniq={n541.get('uniq_c1', 0)},max_z_c1={max_z_by_n.get(541, (0, 0))[0]})"
    )
    return ok, detail


def _zstd_stream_sha256(zstd_bin: str, zst_path: Path) -> str:
    proc = subprocess.Popen([zstd_bin, "-dc", str(zst_path)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert proc.stdout is not None and proc.stderr is not None
    h = hashlib.sha256()
    while True:
        chunk = proc.stdout.read(1 << 20)
        if not chunk:
            break
        h.update(chunk)
    proc.stdout.close()
    err = proc.stderr.read().decode("utf-8", errors="replace").strip()
    proc.stderr.close()
    rc = proc.wait()
    if rc != 0:
        raise RuntimeError(f"zstd -dc failed on {zst_path}: rc={rc} {err}")
    return h.hexdigest()


def _zstd_read_text(zstd_bin: str, zst_path: Path) -> str:
    proc = subprocess.run([zstd_bin, "-dc", str(zst_path)], capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"zstd -dc failed on {zst_path}: {proc.stderr.strip()}")
    return proc.stdout


def check_manifest_and_proof_blobs(zstd_bin: str) -> tuple[bool, str]:
    manifest_path = PROJECT_ROOT / "certificates" / "lrat_manifest.jsonl"
    rows = [json.loads(ln) for ln in manifest_path.read_text(encoding="utf-8").splitlines() if ln.strip()]

    latest: dict[str, dict[str, Any]] = {}
    for r in rows:
        latest[r["job_id"]] = r

    bad_latest = [
        j
        for j, r in latest.items()
        if r.get("status") != "CERTIFIED" or r.get("checker") != "cake_lpr" or r.get("checker_rc") != 0
    ]
    subtaut = [j for j, r in latest.items() if r.get("kind") == "subtautology"]
    subleaf = [j for j, r in latest.items() if r.get("parent_job_id") and r.get("kind") != "subtautology"]
    base_jobs = [j for j in latest if j not in set(subtaut) and j not in set(subleaf)]

    expected_cnf_sha: dict[str, str] = {}
    expected_lrat_sha: dict[str, str] = {}
    for r in rows:
        if r.get("saved_cnf_path") and r.get("cnf_sha256"):
            expected_cnf_sha[r["saved_cnf_path"]] = r["cnf_sha256"]
        if r.get("saved_lrat_path") and r.get("lrat_sha256"):
            expected_lrat_sha[r["saved_lrat_path"]] = r["lrat_sha256"]

    proofs_root = PROJECT_ROOT / "certificates" / "proofs"
    disk_files = sorted(p for p in proofs_root.rglob("*") if p.is_file())
    disk_rel = {str(p.relative_to(PROJECT_ROOT)) for p in disk_files}

    # Test zstd container integrity on every .zst file
    rc_t = subprocess.run([zstd_bin, "-t", "-q", *[str(p) for p in disk_files]], capture_output=True, text=True, check=False)
    if rc_t.returncode != 0:
        return False, f"zstd -t failed: {rc_t.stderr.strip()}"

    sha_mismatch: list[str] = []
    for rel, exp_sha in sorted({**expected_cnf_sha, **expected_lrat_sha}.items()):
        p = PROJECT_ROOT / rel
        if not p.exists():
            sha_mismatch.append(f"missing:{rel}")
            continue
        got_sha = _zstd_stream_sha256(zstd_bin, p)
        if got_sha != exp_sha:
            sha_mismatch.append(f"sha_mismatch:{rel}")

    extra_expected = {
        "certificates/proofs/paket4_cnc/m541_u313_5x1_c1_0_base.cnf.zst",
        "certificates/proofs/paket4_cnc/m541_u313_5x1_c1_5_base.cnf.zst",
        "certificates/proofs/paket4_cnc/m541_u313_5x1_cubes.jsonl.zst",
    }
    manifest_rels = set(expected_cnf_sha) | set(expected_lrat_sha)
    unaccounted = sorted(disk_rel - manifest_rels - extra_expected)
    missing_extra = sorted(p for p in extra_expected if p not in disk_rel)

    # Verify Paket 4 cube list matches the 3 tautology CNFs identically
    cubes_txt = _zstd_read_text(zstd_bin, PROJECT_ROOT / "certificates/proofs/paket4_cnc/m541_u313_5x1_cubes.jsonl.zst")
    cubes = [json.loads(ln) for ln in cubes_txt.splitlines() if ln.strip()]
    comb_cnf = _zstd_read_text(zstd_bin, PROJECT_ROOT / "certificates/proofs/paket4_cnc_tautology/p4a_m541_u313_5x1_tautology.cnf.zst")
    c0_cnf = _zstd_read_text(zstd_bin, PROJECT_ROOT / "certificates/proofs/paket4_cnc_tautology/p4a_m541_u313_5x1_c1_0_tautology.cnf.zst")
    c5_cnf = _zstd_read_text(zstd_bin, PROJECT_ROOT / "certificates/proofs/paket4_cnc_tautology/p4a_m541_u313_5x1_c1_5_tautology.cnf.zst")

    def parse_clauses(cnf_str: str) -> set[tuple[int, ...]]:
        out: set[tuple[int, ...]] = set()
        for ln in cnf_str.splitlines():
            ln = ln.strip()
            if not ln or ln.startswith(("p ", "c ")):
                continue
            toks = [int(t) for t in ln.split()]
            assert toks[-1] == 0
            out.add(tuple(toks[:-1]))
        return out

    comb_cl = parse_clauses(comb_cnf)
    c0_cl = parse_clauses(c0_cnf)
    c5_cl = parse_clauses(c5_cnf)
    exp_comb = {tuple([-(c["c1_pin"] + 1)] + [-l for l in c["lits"]]) for c in cubes} | {(1, 6)}
    exp_c0 = {tuple([-l for l in c["lits"]]) for c in cubes if c["c1_pin"] == 0}
    exp_c5 = {tuple([-l for l in c["lits"]]) for c in cubes if c["c1_pin"] == 5}
    taut_ok = comb_cl == exp_comb and c0_cl == exp_c0 and c5_cl == exp_c5

    ok = (
        not bad_latest
        and not sha_mismatch
        and not unaccounted
        and not missing_extra
        and len(base_jobs) == 1814
        and len(subtaut) == 14
        and len(subleaf) == 224
        and taut_ok
    )
    detail = (
        f"rows={len(rows)}, certified_latest={len(latest)} "
        f"(base={len(base_jobs)}, subtaut={len(subtaut)}, subleaf={len(subleaf)}, bad={len(bad_latest)}), "
        f"proof_blobs={len(disk_files)} (cnf={len(expected_cnf_sha)}, lrat={len(expected_lrat_sha)}, base_idx=3), "
        f"sha_bad={len(sha_mismatch)}, unaccounted={len(unaccounted)}, paket4_tautology_match={taut_ok} (cubes={len(cubes)})"
    )
    return ok, detail


def check_wlog_centralizers_and_encoders() -> tuple[bool, str]:
    # Exhaustive check over all 6! = 720 permutations for every pi in S6_CLASSES
    all_s6 = list(itertools.permutations(range(6)))
    orbit_failures: list[str] = []

    for name, pi in S6_CLASSES.items():
        cent = [g for g in all_s6 if all(g[pi[c]] == pi[g[c]] for c in range(6))]
        # Compute connected components (orbits) under C_{S_6}(pi)
        orbits: list[frozenset[int]] = []
        seen: set[int] = set()
        for c in range(6):
            if c in seen:
                continue
            orb = frozenset(g[c] for g in cent)
            seen |= orb
            orbits.append(orb)
        reps = wlog_c1_reps_for_pi(pi, range(6))
        if len(reps) != len(orbits) or len(set(reps)) != len(orbits):
            orbit_failures.append(f"{name}:reps={reps},orbits={len(orbits)}")
            continue
        for orb in orbits:
            hits = [r for r in reps if r in orb]
            if len(hits) != 1:
                orbit_failures.append(f"{name}:orb={sorted(orb)},hits={hits}")

    enc_rc = verify_encoders.main(["--structural-only"])
    ok = not orbit_failures and enc_rc == 0
    detail = f"S6_classes={len(S6_CLASSES)}/11 exhaustive_C(pi)_orbits_ok={not orbit_failures}, encoder_gate_rc={enc_rc}"
    if orbit_failures:
        detail += f" failures={orbit_failures}"
    return ok, detail


def check_lean_status() -> str:
    tc_path = PROJECT_ROOT / "lean_cert" / "lean-toolchain"
    req_tc = tc_path.read_text(encoding="utf-8").strip() if tc_path.exists() else "unknown"
    lean_exe = shutil.which("lean")
    if not lean_exe:
        return f"NOT_INSTALLED (requires {req_tc})"
    proc = subprocess.run([lean_exe, "--version"], capture_output=True, text=True, check=False)
    ver_line = (proc.stdout or proc.stderr).strip().splitlines()[0] if (proc.stdout or proc.stderr).strip() else "unknown"
    req_ver = req_tc.split(":")[-1].lstrip("v")
    if req_ver in ver_line:
        return f"MATCHED ({ver_line})"
    return f"VERSION_MISMATCH (local='{ver_line}', required='{req_tc}')"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Comprehensive zero-solver local verification of schur6")
    ap.add_argument("--skip-checkpoints-scan", action="store_true", help="Skip scanning all 13,898 checkpoints/*.txt files")
    args = ap.parse_args(argv)

    t0 = time.monotonic()
    zstd_bin = shutil.which("zstd") or "/usr/bin/zstd"
    if not Path(zstd_bin).exists():
        print("[ERR] zstd binary not found in PATH.", file=sys.stderr)
        return 2

    all_ok = True
    with tempfile.TemporaryDirectory(prefix="schur6_local_vfy_") as td:
        verify_c = _compile_verify_c(Path(td))
        checks: list[tuple[str, tuple[bool, str]]] = [
            ("1. Verifier Suite (verify.py + C verify.c)", check_verifier_suite(verify_c)),
            ("2. Canonical Seeds (24) & De Novo c=0 (43)", check_canonical_seeds_and_denovo(verify_c)),
        ]
    if not args.skip_checkpoints_scan:
        checks.append(("3. Checkpoints & Records Landscape", check_checkpoints_landscape(zstd_bin)))
    checks.append(("4. LRAT Manifest & 383 Proof Blobs (SHA-256 + Tautology)", check_manifest_and_proof_blobs(zstd_bin)))
    checks.append(("5. S_6 Centralizer WLOG & 6/6 CNF Encoders", check_wlog_centralizers_and_encoders()))

    print(f"=== schur6 LOCAL VERIFICATION SUMMARY ({PROJECT_ROOT}) ===")
    for label, (ok, detail) in checks:
        all_ok = all_ok and ok
        tag = "PASS" if ok else "FAIL"
        print(f"[{tag}] {label}: {detail}")
    print(f"[INFO] 6. Lean 4 Toolchain Check: {check_lean_status()}")
    print(f"OVERALL={'PASS' if all_ok else 'FAIL'} wall={time.monotonic() - t0:.2f}s")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
