#!/usr/bin/env python3
"""Faz 5.1 — 100% Completion Patch (Remaining 37 TIMEOUT Jobs + march_cu Sub-Cubing).

Strict Guarantees:
  - NEVER re-runs any of the 1,777 already cake_lpr-verified jobs in lrat_manifest.jsonl.
  - Append-only onto certificates/lrat_manifest.jsonl (never deletes prior records).
  - Accepts ONLY HOL4/CakeML `cake_lpr` rc==0 with 's VERIFIED UNSAT' and empty stderr (NO fallback).
  - Runs each job in `/tmp/f51_lrat_*` with automatic cleanup; respects < 75 MB proofs/ cap and > 25 GB free disk.
  - Auto sub-cubes timed-out Priority 1 (P4B 900s) and Priority 2 (Mac 1800s) jobs via `march_cu`,
    certifying the local sub-tautology (`C ^ ~C_1 ^ ... ^ ~C_m`) permanently + all sub-leaves.
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import hashlib
import heapq
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from contextlib import nullcontext
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import numpy as np

PROJECT_ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = PROJECT_ROOT / "src"
SCRIPTS_DIR = PROJECT_ROOT / "scripts"
for p in (str(SRC_DIR), str(SCRIPTS_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

from front1_antipal_screen import S6_CLASSES, build_general_twisted_cnf
from front2_nonmod_sat import build_nonmod_noamo_cnf
from front_n_synthesis_sat import write_kflip_cnf
from run_lrat_campaign import JobSpec, build_all_jobs
from sat_common import CADICAL_BIN, find_schur_conflicts, load_coloring, write_dimacs
from sat_frame import build_schur_cnf

def _resolve_tool(preferred: Path, fallback_name: str) -> Path:
    if preferred.exists():
        return preferred
    found = shutil.which(fallback_name)
    return Path(found) if found else preferred


CAKE_LPR_BIN = _resolve_tool(PROJECT_ROOT / "tools" / "cake_lpr" / "cake_lpr", "cake_lpr")
MARCH_CU_BIN = _resolve_tool(PROJECT_ROOT / "tools" / "CnC" / "march_cu" / "march_cu", "march_cu")
ZSTD_BIN = _resolve_tool(Path("/usr/bin/zstd"), "zstd")

CERT_DIR = PROJECT_ROOT / "certificates"
PROOFS_DIR = CERT_DIR / "proofs"
MANIFEST_PATH = CERT_DIR / "lrat_manifest.jsonl"
LIVE_PATH = CERT_DIR / "live_status.json"

MAX_PROOFS_TOTAL_BYTES = 75 * 1024 * 1024
SMART_KEEP_LRAT_LIMIT = 500 * 1024
MIN_FREE_DISK_BYTES_CZL = 25 * 1024**3


@dataclass(order=True)
class QueuedTask:
    priority: int  # 0=subtautology/subleaf, 1=P1_cubes, 2=P2_mac_kflip, 3=P3_czl
    seq: int
    job: JobSpec = field(compare=False)
    is_subjob: bool = field(default=False, compare=False)
    parent_job_id: str = field(default="", compare=False)
    split_depth: int = field(default=0, compare=False)


def now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%SZ")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def run_checker_strict_cakelpr(cnf_path: Path, lrat_path: Path, heavy_sem: threading.Semaphore) -> tuple[int, str, str]:
    """Strictly verify proof using HOL4/CakeML `cake_lpr` ONLY (no fallback)."""
    sz = lrat_path.stat().st_size if lrat_path.exists() else 0
    is_heavy = sz > 400 * 1024 * 1024
    if sz > 3_500_000_000:
        heap_mb, stack_mb = 6144, 1536
    elif sz > 200_000_000:
        heap_mb, stack_mb = 4096, 1024
    else:
        heap_mb, stack_mb = 1536, 256

    ctx = heavy_sem if is_heavy else nullcontext()
    with ctx:
        proc = subprocess.run(
            [str(CAKE_LPR_BIN), f"--CML_HEAP_SIZE={heap_mb}", f"--CML_STACK_SIZE={stack_mb}", str(cnf_path), str(lrat_path)],
            capture_output=True, text=True, check=False,
        )
        out = (proc.stdout or "").strip()
        err = (proc.stderr or "").strip()
        if proc.returncode == 0 and "s VERIFIED UNSAT" in out and not err:
            return 0, "cake_lpr", out
        return 1, "cake_lpr", f"FAIL rc={proc.returncode} out={out[:120]!r} err={err[:160]!r}"


def get_proofs_total_bytes() -> int:
    return sum(p.stat().st_size for p in PROOFS_DIR.rglob("*") if p.is_file())


def materialize_job_cnf(
    job: JobSpec,
    cnf_path: Path,
    m0_base: dict[str, Any],
    m5_base: dict[str, Any],
) -> tuple[int, int, bool, dict[str, Any]]:
    """Materialize CNF for any of the Phase 5.1 job kinds. Returns (nv, nc, trivial_unsat, base_info)."""
    k = job.kind
    pl = job.payload
    if k == "cnc_leaf":
        base = m5_base if pl["c1_pin"] == 5 else m0_base
        cls = list(base["clauses"]) + [[lit] for lit in pl["lits"]]
        write_dimacs(cnf_path, base["num_vars"], cls)
        return base["num_vars"], len(cls), False, {"num_vars": base["num_vars"], "base_clauses": base["clauses"], "unit_lits": list(pl["lits"])}
    if k == "cnc_subleaf":
        base = m5_base if pl["c1_pin"] == 5 else m0_base
        cls = list(base["clauses"]) + [[lit] for lit in pl["lits"]]
        write_dimacs(cnf_path, base["num_vars"], cls)
        return base["num_vars"], len(cls), False, {"num_vars": base["num_vars"], "base_clauses": base["clauses"], "unit_lits": list(pl["lits"])}
    if k == "twisted":
        meta = build_general_twisted_cnf(
            539, pl["M"], pl["u"], S6_CLASSES[pl["pi_name"]], use_neg=True, c1_pin=pl["c1_pin"]
        )
        if meta.get("trivial_unsat"):
            return 0, 0, True, {}
        write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])
        return meta["num_vars"], meta["num_clauses"], False, {"num_vars": meta["num_vars"], "base_clauses": meta["clauses"], "unit_lits": []}
    if k == "twisted_subleaf":
        meta = build_general_twisted_cnf(
            539, pl["M"], pl["u"], S6_CLASSES[pl["pi_name"]], use_neg=True, c1_pin=pl["c1_pin"]
        )
        cls = list(meta["clauses"]) + [[lit] for lit in pl["lits"]]
        write_dimacs(cnf_path, meta["num_vars"], cls)
        return meta["num_vars"], len(cls), False, {"num_vars": meta["num_vars"], "base_clauses": meta["clauses"], "unit_lits": list(pl["lits"])}
    if k == "kflip":
        col, _ = load_coloring(PROJECT_ROOT / "checkpoints" / f"{pl['uid']}.txt", max_colors=6, expected_n=539)
        arr0 = np.asarray(col, dtype=np.int8) - 1
        cnodes = sorted({v for a, b, z, _ in find_schur_conflicts(col) for v in (a, b, z)}) if pl.get("reorder") else None
        nv, nc = write_kflip_cnf(cnf_path, arr0, int(pl["k_budget"]), conflict_nodes_first=cnodes)
        return nv, nc, False, {}
    if k == "czl_noamo":
        meta = build_nonmod_noamo_cnf(**pl["kw"])
        if meta.get("trivial_unsat"):
            return 0, 0, True, {}
        write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])
        return meta["num_vars"], meta["num_clauses"], False, {}
    if k == "czl_frame":
        meta = build_schur_cnf(**pl["kw"])
        if meta.get("trivial_unsat"):
            return 0, 0, True, {}
        write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])
        return meta["num_vars"], meta["num_clauses"], False, {}
    if k == "subtautology":
        write_dimacs(cnf_path, pl["num_vars"], pl["clauses"])
        return pl["num_vars"], len(pl["clauses"]), False, {}
    raise ValueError(f"Unsupported kind in Faz 5.1: {k}")


def parse_icnf_cubes(icnf_path: Path) -> list[list[int]]:
    cubes: list[list[int]] = []
    if not icnf_path.exists():
        return cubes
    for raw in icnf_path.read_text(encoding="utf-8", errors="replace").splitlines():
        s = raw.strip()
        if s.startswith("a "):
            toks = [int(t) for t in s.split()[1:]]
            if toks and toks[-1] == 0:
                toks = toks[:-1]
            cubes.append(toks)
    return cubes


def march_split_cnf(cnf_path: Path, target_depths: tuple[int, ...] = (4, 3, 5, 2)) -> tuple[list[list[int]], int, str]:
    """Run march_cu at static depth targeting ~8..32 sub-cubes."""
    best: list[list[int]] = []
    best_d = 0
    best_tag = "empty"
    out_icnf = cnf_path.parent / "march_sub.icnf"
    for d in target_depths:
        if out_icnf.exists():
            out_icnf.unlink()
        proc = subprocess.run(
            [str(MARCH_CU_BIN), str(cnf_path), "-d", str(d), "-o", str(out_icnf)],
            capture_output=True, text=True, timeout=60, check=False,
        )
        cubes = parse_icnf_cubes(out_icnf)
        if 8 <= len(cubes) <= 32:
            return cubes, d, f"d{d}_n{len(cubes)}"
        if cubes and (not best or abs(len(cubes) - 16) < abs(len(best) - 16)):
            best, best_d, best_tag = cubes, d, f"d{d}_n{len(cubes)}"
    return best, best_d, best_tag


def main() -> int:
    ap = argparse.ArgumentParser(description="Faz 5.1 — 37 Remaining TIMEOUT Jobs + march_cu Sub-Cubing")
    ap.add_argument("--workers", type=int, default=24)
    ap.add_argument("--max-wall-sec", type=float, default=3540.0, help="Global ceiling (default 59 min inside 60m cap)")
    ap.add_argument("--p1-timeout", type=float, default=900.0)
    ap.add_argument("--subleaf-timeout", type=float, default=450.0)
    ap.add_argument("--p2-mac-timeout", type=float, default=1800.0)
    ap.add_argument("--p2-kflip-timeout", type=float, default=1200.0)
    ap.add_argument("--p3-czl-timeout", type=float, default=3600.0)
    ap.add_argument("--czl-max-concurrent", type=int, default=5)
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    t_global_start = time.monotonic()
    global_deadline = t_global_start + args.max_wall_sec

    all_jobs = build_all_jobs()
    # Read manifest strictly to find NOT-YET-CERTIFIED jobs
    cert_job_ids: set[str] = set()
    if MANIFEST_PATH.exists():
        for ln in MANIFEST_PATH.read_text(encoding="utf-8", errors="replace").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            if r.get("status") == "CERTIFIED" and r.get("checker_rc") == 0 and r.get("checker") == "cake_lpr":
                cert_job_ids.add(r["job_id"])

    missing_jobs = [j for j in all_jobs if j.job_id not in cert_job_ids]
    counts_by_pkt = collections.Counter(j.paket for j in missing_jobs)
    print(f"[F5.1] Already cake_lpr-verified={len(cert_job_ids)}, Missing={len(missing_jobs)} breakdown={dict(counts_by_pkt)}", flush=True)

    # Set Faz 5.1 priority and timeouts cleanly
    initial_tasks: list[QueuedTask] = []
    seq_counter = 0

    def next_seq() -> int:
        nonlocal seq_counter
        seq_counter += 1
        return seq_counter

    for j in missing_jobs:
        if j.paket == "paket4_cnc_cubes":
            j.timeout_sec = args.p1_timeout
            prio = 1
        elif j.paket == "paket2_twisted":
            j.timeout_sec = args.p2_mac_timeout
            prio = 2
        elif j.paket == "paket5_kflip":
            j.timeout_sec = args.p2_kflip_timeout
            prio = 2
        elif j.paket == "paket3_czl":
            j.timeout_sec = args.p3_czl_timeout
            prio = 3
        else:
            prio = 2
        initial_tasks.append(QueuedTask(priority=prio, seq=next_seq(), job=j))

    if args.dry_run:
        for t in sorted(initial_tasks):
            print(f"  prio={t.priority} {t.job.paket} {t.job.job_id} to={t.job.timeout_sec}s")
        return 0

    m0_base = build_general_twisted_cnf(539, 541, 313, S6_CLASSES["5x1"], use_neg=True, c1_pin=0)
    m5_base = build_general_twisted_cnf(539, 541, 313, S6_CLASSES["5x1"], use_neg=True, c1_pin=5)

    manifest_lock = threading.Lock()
    budget_lock = threading.Lock()
    sched_lock = threading.Lock()
    heavy_chk_sem = threading.Semaphore(3)
    pq: list[QueuedTask] = []
    for t in initial_tasks:
        heapq.heappush(pq, t)

    active_total = 0
    active_czl = 0
    # Track sub-cubed parents: parent_job_id -> {taut_ok, total_leaves, ok_leaves, fail_leaves, conf, s_sec, c_sec, leaf_ids, taut_id, theorem_id, paket, kind}
    subcube_groups: dict[str, dict[str, Any]] = {}
    parent_of: dict[str, str] = {}
    finished_parents: set[str] = set()

    def write_dedup_live() -> None:
        rows = [json.loads(l) for l in MANIFEST_PATH.read_text(encoding="utf-8", errors="replace").splitlines() if l.strip()]
        # Deduplicate across the original 1,814 jobs (plus any auxiliary sub-records reported separately)
        base_ids = {j.job_id: j for j in all_jobs}
        best_base: dict[str, dict[str, Any]] = {}
        aux_subtaut = 0
        aux_subleaf_cert = 0
        for r in rows:
            jid = r["job_id"]
            if jid in base_ids:
                prev = best_base.get(jid)
                is_cert = (r.get("status") == "CERTIFIED" and r.get("checker_rc") == 0)
                if prev is None or is_cert:
                    best_base[jid] = r
            else:
                if r.get("kind") == "subtautology" and r.get("status") == "CERTIFIED" and r.get("checker_rc") == 0:
                    aux_subtaut += 1
                elif "subleaf" in (r.get("kind") or "") and r.get("status") == "CERTIFIED" and r.get("checker_rc") == 0:
                    aux_subleaf_cert += 1

        by_pkt: dict[str, dict[str, Any]] = {}
        for j in all_jobs:
            by_pkt.setdefault(j.paket, {"planned": 0, "certified": 0, "timeout": 0, "failed": 0})
            by_pkt[j.paket]["planned"] += 1
        for jid, r in best_base.items():
            st = by_pkt[r["paket"]]
            if r.get("status") == "CERTIFIED" and r.get("checker_rc") == 0:
                st["certified"] += 1
            elif r.get("status") == "TIMEOUT":
                st["timeout"] += 1
            else:
                st["failed"] += 1

        proofs_bytes = get_proofs_total_bytes()
        payload = {
            "updated_utc": now_iso(),
            "phase": "5.1",
            "elapsed_sec": round(time.monotonic() - t_global_start, 1),
            "remaining_global_sec": round(max(0.0, global_deadline - time.monotonic()), 1),
            "total_planned": len(all_jobs),
            "total_certified": sum(v["certified"] for v in by_pkt.values()),
            "total_timeout_remaining": sum(v["timeout"] for v in by_pkt.values()),
            "aux_subtautologies_certified": aux_subtaut,
            "aux_subleaves_certified": aux_subleaf_cert,
            "proofs_total_mb": round(proofs_bytes / 1e6, 2),
            "disk_free_gb": round(shutil.disk_usage(PROJECT_ROOT).free / (1024**3), 2),
            "by_paket": by_pkt,
        }
        tmp = LIVE_PATH.with_suffix(f".tmp.{os.getpid()}")
        tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        os.replace(tmp, LIVE_PATH)

    def append_manifest(rec: dict[str, Any]) -> None:
        with manifest_lock:
            with MANIFEST_PATH.open("a", encoding="utf-8") as mf:
                mf.write(json.dumps(rec) + "\n")
                mf.flush()

    def save_proof_if_budget(td_p: Path, cnf_p: Path, lrat_p: Path, job: JobSpec) -> tuple[str, str, int, int]:
        """Compress & permanently retain .cnf.zst / .lrat.zst inside < 75 MB cap."""
        if job.keep_policy == "never_leaf":
            return "", "", 0, 0
        out_dir = PROOFS_DIR / job.paket
        out_dir.mkdir(parents=True, exist_ok=True)
        cnf_z = td_p / f"{job.job_id}.cnf.zst"
        lrat_z = td_p / f"{job.job_id}.lrat.zst"
        subprocess.run([str(ZSTD_BIN), "-q", "-19", str(cnf_p), "-o", str(cnf_z)], check=True)
        subprocess.run([str(ZSTD_BIN), "-q", "-3", str(lrat_p), "-o", str(lrat_z)], check=True)
        csz = cnf_z.stat().st_size
        lsz = lrat_z.stat().st_size
        saved_c, saved_l = "", ""
        with budget_lock:
            cur_bytes = get_proofs_total_bytes()
            if job.keep_policy == "always" or (cur_bytes + csz < MAX_PROOFS_TOTAL_BYTES):
                dst_c = out_dir / f"{job.job_id}.cnf.zst"
                shutil.move(str(cnf_z), str(dst_c))
                saved_c = str(dst_c.relative_to(PROJECT_ROOT))
                cur_bytes += csz
            if job.keep_policy == "always" or (lsz <= SMART_KEEP_LRAT_LIMIT and cur_bytes + lsz < MAX_PROOFS_TOTAL_BYTES):
                dst_l = out_dir / f"{job.job_id}.lrat.zst"
                shutil.move(str(lrat_z), str(dst_l))
                saved_l = str(dst_l.relative_to(PROJECT_ROOT))
        return saved_c, saved_l, csz, lsz

    def solve_and_certify_cnf(
        job: JobSpec, cnf_p: Path, lrat_p: Path, td_p: Path, nv: int, nc: int, eff_timeout: float
    ) -> dict[str, Any]:
        cnf_sha = sha256_file(cnf_p)
        t0 = time.monotonic()
        cmd = [
            str(CADICAL_BIN),
            "--lrat=true",
            "--no-binary",
            "-t", str(max(1, int(round(eff_timeout)))),
            "--realtime=true",
            f"--seed={job.seed}",
            str(cnf_p),
            str(lrat_p),
        ]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=eff_timeout + 60.0, check=False)
            out = (proc.stdout or "") + "\n" + (proc.stderr or "")
            rc = proc.returncode
        except subprocess.TimeoutExpired as exc:
            out = ((exc.stdout or "") if isinstance(exc.stdout, str) else "") + "\n" + ((exc.stderr or "") if isinstance(exc.stderr, str) else "")
            rc = -9

        conflicts = 0
        m_c = re.search(r"c\s+conflicts:\s+(\d+)", out)
        if m_c:
            conflicts = int(m_c.group(1))
        wall_solve = round(time.monotonic() - t0, 3)

        if rc == 10 or "s SATISFIABLE" in out:
            return {
                "job_id": job.job_id, "paket": job.paket, "theorem_id": job.theorem_id,
                "kind": job.kind, "status": "UNEXPECTED_SAT", "checker_rc": 1,
                "num_vars": nv, "num_clauses": nc, "conflicts": conflicts,
                "wall_solve_sec": wall_solve, "ts": now_iso(),
            }
        if rc != 20 and "s UNSATISFIABLE" not in out:
            return {
                "job_id": job.job_id, "paket": job.paket, "theorem_id": job.theorem_id,
                "kind": job.kind, "status": "TIMEOUT", "solver_rc": rc, "checker_rc": -1,
                "num_vars": nv, "num_clauses": nc, "conflicts": conflicts,
                "wall_solve_sec": wall_solve, "ts": now_iso(),
            }

        lrat_bytes = lrat_p.stat().st_size if lrat_p.exists() else 0
        lrat_sha = sha256_file(lrat_p) if lrat_p.exists() else ""
        t_chk0 = time.monotonic()
        chk_rc, chk_name, chk_msg = run_checker_strict_cakelpr(cnf_p, lrat_p, heavy_chk_sem)
        wall_chk = round(time.monotonic() - t_chk0, 3)

        saved_c, saved_l, csz, lsz = ("", "", 0, 0)
        if chk_rc == 0:
            saved_c, saved_l, csz, lsz = save_proof_if_budget(td_p, cnf_p, lrat_p, job)

        return {
            "job_id": job.job_id, "paket": job.paket, "theorem_id": job.theorem_id,
            "kind": job.kind, "status": "CERTIFIED" if chk_rc == 0 else "CHECKER_FAILED",
            "checker": chk_name, "checker_rc": chk_rc, "checker_msg": chk_msg[:180],
            "num_vars": nv, "num_clauses": nc, "conflicts": conflicts,
            "wall_solve_sec": wall_solve, "wall_check_sec": wall_chk,
            "cnf_sha256": cnf_sha, "lrat_bytes": lrat_bytes,
            "lrat_zst_bytes": lsz, "cnf_zst_bytes": csz, "lrat_sha256": lrat_sha,
            "saved_cnf_path": saved_c, "saved_lrat_path": saved_l, "ts": now_iso(),
        }

    def trigger_subcubing(task: QueuedTask, cnf_p: Path, base_info: dict[str, Any], orig_rec: dict[str, Any]) -> bool:
        """Split timed-out cube/branch with march_cu, certify tautology permanently, and enqueue sub-leaves."""
        job = task.job
        if not base_info:
            return False
        scubes, d_used, tag = march_split_cnf(cnf_p, target_depths=(4, 3, 5, 2, 1))
        if len(scubes) < 2:
            used = {abs(x) for x in base_info.get("unit_lits", [])}
            nv_b = int(base_info.get("num_vars", 0))
            picked = next((v for v in range(1, nv_b + 1) if v not in used), 0)
            if not picked:
                print(f"[F5.1-SPLIT] Cannot split {job.job_id} ({tag})", flush=True)
                return False
            scubes = [[picked], [-picked]]
            tag = f"bin_v{picked}"

        parent_lits = base_info["unit_lits"]
        base_clauses = base_info["base_clauses"]
        base_nv = base_info["num_vars"]

        # 1. Build pure local sub-tautology CNF: C ^ (~C_1) ^ ... ^ (~C_m)
        taut_cls = [[lit] for lit in parent_lits] + [[-x for x in sc] for sc in scubes]
        taut_nv = max(max(abs(x) for x in cl) for cl in taut_cls)
        sub_taut_job = JobSpec(
            job_id=f"{job.job_id}_subtaut_{tag}",
            paket=f"{job.paket}_subtautology" if job.paket != "paket4_cnc_cubes" else "paket4_cnc_subtautology",
            theorem_id=f"{job.theorem_id}_subtaut_{tag}",
            kind="subtautology",
            timeout_sec=120.0,
            keep_policy="always",
            seed=job.seed + 1001,
            payload={"num_vars": taut_nv, "clauses": taut_cls},
        )
        with tempfile.TemporaryDirectory(prefix="f51_lrat_taut_") as td_t:
            td_tp = Path(td_t)
            tcnf = td_tp / "taut.cnf"
            tlrat = td_tp / "taut.lrat"
            write_dimacs(tcnf, taut_nv, taut_cls)
            trec = solve_and_certify_cnf(sub_taut_job, tcnf, tlrat, td_tp, taut_nv, len(taut_cls), 120.0)
            if trec.get("status") == "UNEXPECTED_SAT":
                # Fallback if march_cu pruned an implied branch via base unit prop: include base clauses cleanly
                taut_cls2 = list(base_clauses) + taut_cls
                write_dimacs(tcnf, base_nv, taut_cls2)
                trec = solve_and_certify_cnf(sub_taut_job, tcnf, tlrat, td_tp, base_nv, len(taut_cls2), 180.0)
                trec["tautology_mode"] = "with_base_march_pruned"
            else:
                trec["tautology_mode"] = "pure_local_c_not_ci"
            trec["parent_job_id"] = job.job_id
            append_manifest(trec)
            print(f"[F5.1-SUBTAUT] {sub_taut_job.job_id} -> {trec['status']} chk_rc={trec.get('checker_rc')} mode={trec.get('tautology_mode')}", flush=True)
            if trec.get("checker_rc") != 0:
                return False

        # 2. Register group & enqueue sub-leaves onto high-priority queue (priority=0)
        leaf_tasks: list[QueuedTask] = []
        leaf_ids: list[str] = []
        sub_kind = "cnc_subleaf" if job.kind in ("cnc_leaf", "cnc_subleaf") else "twisted_subleaf"
        with sched_lock:
            for idx, sc in enumerate(scubes):
                lid = f"{job.job_id}_sub_{idx:02d}"
                leaf_ids.append(lid)
                pl_new = dict(job.payload)
                pl_new["lits"] = list(parent_lits) + list(sc)
                ljob = JobSpec(
                    job_id=lid,
                    paket=job.paket,
                    theorem_id=f"{job.theorem_id}_sub_{idx:02d}",
                    kind=sub_kind,
                    timeout_sec=args.subleaf_timeout,
                    keep_policy="never_leaf",
                    seed=job.seed + 2000 + idx,
                    payload=pl_new,
                )
                leaf_tasks.append(
                    QueuedTask(
                        priority=0, seq=next_seq(), job=ljob,
                        is_subjob=True, parent_job_id=job.job_id, split_depth=task.split_depth + 1,
                    )
                )
            if task.is_subjob:
                parent_of[job.job_id] = task.parent_job_id
            subcube_groups[job.job_id] = {
                "parent_job_id": job.job_id,
                "paket": job.paket,
                "theorem_id": job.theorem_id,
                "orig_kind": job.kind,
                "taut_job_id": sub_taut_job.job_id,
                "taut_cnf_sha256": trec.get("cnf_sha256"),
                "taut_lrat_sha256": trec.get("lrat_sha256"),
                "total_leaves": len(leaf_tasks),
                "ok_leaves": 0,
                "fail_leaves": 0,
                "conflicts": int(trec.get("conflicts") or 0),
                "wall_solve_sec": float(trec.get("wall_solve_sec") or 0.0),
                "wall_check_sec": float(trec.get("wall_check_sec") or 0.0),
                "leaf_ids": leaf_ids,
                "wlog_branches": job.payload.get("wlog_branches"),
                "c1_pin": job.payload.get("c1_pin"),
            }
            for lt in leaf_tasks:
                heapq.heappush(pq, lt)
        print(f"[F5.1-SPLIT] Enqueued {len(leaf_tasks)} priority-0 sub-leaves for {job.job_id} ({tag})", flush=True)
        return True

    def worker_loop() -> None:
        nonlocal active_total, active_czl
        while True:
            task: QueuedTask | None = None
            holds_czl = False
            with sched_lock:
                # Find best eligible task in priority order
                temp_buf: list[QueuedTask] = []
                while pq:
                    cand = heapq.heappop(pq)
                    rem_sec = global_deadline - time.monotonic()
                    if cand.job.paket == "paket3_czl":
                        free_b = shutil.disk_usage(PROJECT_ROOT).free
                        if active_czl < args.czl_max_concurrent and free_b >= MIN_FREE_DISK_BYTES_CZL and rem_sec > 720.0:
                            task = cand
                            holds_czl = True
                            active_czl += 1
                            active_total += 1
                            break
                        temp_buf.append(cand)
                    else:
                        if rem_sec > 90.0 or (cand.priority == 0 and rem_sec > 45.0):
                            task = cand
                            active_total += 1
                            break
                        temp_buf.append(cand)
                for it in temp_buf:
                    heapq.heappush(pq, it)

                if task is None:
                    # Wait if any worker is still running (might split a job into sub-leaves or finish CZL).
                    if active_total == 0:
                        rem_sec = global_deadline - time.monotonic()
                        any_runnable = any(
                            (t.job.paket != "paket3_czl" and (rem_sec > 90.0 or (t.priority == 0 and rem_sec > 45.0)))
                            or (t.job.paket == "paket3_czl" and shutil.disk_usage(PROJECT_ROOT).free >= MIN_FREE_DISK_BYTES_CZL and rem_sec > 720.0)
                            for t in pq
                        )
                        if not pq or not any_runnable:
                            return

            if task is None:
                time.sleep(2.0)
                continue

            try:
                job = task.job
                with tempfile.TemporaryDirectory(prefix="f51_lrat_") as td:
                    td_p = Path(td)
                    cnf_p = td_p / "prob.cnf"
                    lrat_p = td_p / "proof.lrat"
                    nv, nc, triv, base_info = materialize_job_cnf(job, cnf_p, m0_base, m5_base)
                    rem = global_deadline - time.monotonic()
                    if job.paket == "paket3_czl":
                        # Reserve 600s before deadline for cake_lpr multi-GB proof checking
                        eff_to = max(60.0, min(job.timeout_sec, rem - 600.0))
                    else:
                        eff_to = max(30.0, min(job.timeout_sec, rem - 60.0))

                    rec = solve_and_certify_cnf(job, cnf_p, lrat_p, td_p, nv, nc, eff_to)
                    if task.is_subjob:
                        rec["parent_job_id"] = task.parent_job_id
                        rec["split_depth"] = task.split_depth
                    if "wlog_branches" in job.payload:
                        rec["wlog_branches"] = job.payload["wlog_branches"]
                        rec["c1_pin"] = job.payload.get("c1_pin")
                    if "k_budget" in job.payload:
                        rec["k_budget"] = job.payload["k_budget"]

                    # Check auto sub-cubing if TIMEOUT on P1 or P2 (max depth 2)
                    did_split = False
                    if (
                        rec["status"] == "TIMEOUT"
                        and task.split_depth < 2
                        and job.paket in ("paket4_cnc_cubes", "paket2_twisted")
                        and (global_deadline - time.monotonic()) > 180.0
                    ):
                        did_split = trigger_subcubing(task, cnf_p, base_info, rec)

                    if not did_split:
                        append_manifest(rec)
                        print(
                            f"[F5.1 {now_iso()}] {job.paket} {job.job_id} -> {rec['status']} "
                            f"chk_rc={rec.get('checker_rc')} conf={rec.get('conflicts', 0):,} "
                            f"s={rec.get('wall_solve_sec', 0)}s c={rec.get('wall_check_sec', 0)}s "
                            f"lrat_kept={bool(rec.get('saved_lrat_path'))}",
                            flush=True,
                        )
                    else:
                        # Log the intermediate timeout attempt honestly with note split_triggered
                        rec["note"] = "split_via_march_cu"
                        append_manifest(rec)

                    # Update subcube parent closure upward through nested splits if applicable
                    if task.is_subjob and not did_split and task.parent_job_id in subcube_groups:
                        closed_recs: list[dict[str, Any]] = []
                        with sched_lock:
                            cur_pid = task.parent_job_id
                            cur_ok = (rec.get("status") == "CERTIFIED" and rec.get("checker_rc") == 0)
                            add_conf = int(rec.get("conflicts") or 0)
                            add_s = float(rec.get("wall_solve_sec") or 0.0)
                            add_c = float(rec.get("wall_check_sec") or 0.0)
                            while cur_pid and cur_pid in subcube_groups:
                                grp = subcube_groups[cur_pid]
                                if cur_ok:
                                    grp["ok_leaves"] += 1
                                    grp["conflicts"] += add_conf
                                    grp["wall_solve_sec"] += add_s
                                    grp["wall_check_sec"] += add_c
                                else:
                                    grp["fail_leaves"] += 1
                                if grp["ok_leaves"] + grp["fail_leaves"] < grp["total_leaves"] or cur_pid in finished_parents:
                                    break
                                finished_parents.add(cur_pid)
                                if grp["fail_leaves"] != 0:
                                    cur_ok = False
                                    cur_pid = parent_of.get(cur_pid, "")
                                    add_conf = 0; add_s = 0.0; add_c = 0.0
                                    continue
                                parent_done_rec = {
                                    "job_id": grp["parent_job_id"],
                                    "paket": grp["paket"],
                                    "theorem_id": grp["theorem_id"],
                                    "kind": f"{grp['orig_kind']}_subcubed",
                                    "status": "CERTIFIED",
                                    "checker": "cake_lpr",
                                    "checker_rc": 0,
                                    "checker_msg": f"s VERIFIED UNSAT ({grp['total_leaves']} sub-leaves + tautology)",
                                    "conflicts": grp["conflicts"],
                                    "wall_solve_sec": round(grp["wall_solve_sec"], 3),
                                    "wall_check_sec": round(grp["wall_check_sec"], 3),
                                    "sub_tautology_id": grp["taut_job_id"],
                                    "sub_leaf_count": grp["total_leaves"],
                                    "ts": now_iso(),
                                }
                                if grp.get("wlog_branches") is not None:
                                    parent_done_rec["wlog_branches"] = grp["wlog_branches"]
                                    parent_done_rec["c1_pin"] = grp["c1_pin"]
                                closed_recs.append(parent_done_rec)
                                add_conf = grp["conflicts"]
                                add_s = grp["wall_solve_sec"]
                                add_c = grp["wall_check_sec"]
                                cur_ok = True
                                cur_pid = parent_of.get(cur_pid, "")
                        for pr in closed_recs:
                            append_manifest(pr)
                            print(
                                f"[F5.1-CLOSED] Parent {pr['job_id']} -> CERTIFIED "
                                f"({pr['sub_leaf_count']} sub-leaves, conf={pr['conflicts']:,})",
                                flush=True,
                            )

                with manifest_lock:
                    write_dedup_live()
            finally:
                with sched_lock:
                    active_total -= 1
                    if holds_czl:
                        active_czl -= 1

    write_dedup_live()
    print(f"[F5.1] Starting 24-worker pool (wall cap {args.max_wall_sec:.0f}s)...", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(worker_loop) for _ in range(args.workers)]
        for fut in futs:
            fut.result()

    with manifest_lock:
        write_dedup_live()
    print(f"[F5.1] FINISHED in {time.monotonic()-t_global_start:.1f}s! Final live_status={LIVE_PATH.read_text()}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
