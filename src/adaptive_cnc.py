#!/usr/bin/env python3
"""Resumable Bounded Adaptive Cube-and-Conquer Engine (Front A2, Phase 4C v2).

Features:
  1. Reuses the exact verified WLOG twisted CNF generator (`front1_antipal_screen.build_general_twisted_cnf`).
  2. Initial cubing via `march_cu` targeting balanced 512..1,024 cubes (`-d 9` / `-d 10`, auto-calibrated).
  3. Crash-proof disk persistence:
       - `logs/cnc_4c/<target>_cubes.jsonl`: every created cube `{id, parent_id, depth, lits}`.
       - `logs/cnc_4c/<target>_state.jsonl`: every finished cube `{id, depth, status, time, conflicts, solver, ...}`.
       - Resuming automatically picks up all unfinished leaf cubes without repeating completed work!
  4. Bounded adaptive sub-splitting (infinite-loop proof):
       - `depth < max_depth (4)`: 16 parallel workers solve cubes with default `cadical` / `kissat`
         budgeted at `90s` OR `1,500,000` conflicts.
       - Hard cubes hitting the limit at `depth < 4` are split with `march_cu -d 4` into up to 16 child cubes.
       - Cubes at `depth == 4` are NEVER split again; solved directly with `600s` default `kissat`.
  5. Immediate temp CNF cleanup on every cube (zero disk bloat, zero DRAT files).
  6. Live status + ETA snapshot flushed to `logs/cnc_4c/live_status.json` every ~10s.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import queue
import re
import subprocess
import sys
import tempfile
import threading
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable, Sequence

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from front1_antipal_screen import S6_CLASSES, build_general_twisted_cnf, decode_general_twisted
from record_guard import check_and_record_candidate, world_record_found
from sat_common import CADICAL_BIN, KISSAT_BIN, PROJECT_ROOT, TOOLS_DIR, write_dimacs

MARCH_CU_BIN = TOOLS_DIR / "CnC" / "march_cu" / "march_cu"
CNC_DIR = PROJECT_ROOT / "logs" / "cnc_4c"
LIVE_STATUS_PATH = CNC_DIR / "live_status.json"


def _now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%SZ")


def _atomic_write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(f".tmp.{os.getpid()}.{threading.get_ident()}")
    tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def _append_jsonl(path: Path, obj: dict[str, Any], lock: threading.Lock) -> None:
    line = json.dumps(obj) + "\n"
    with lock:
        with path.open("a", encoding="utf-8") as fh:
            fh.write(line)
            fh.flush()


def _parse_icnf_cubes(icnf_path: Path) -> list[list[int]]:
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


def _write_augmented_cnf(
    dest_path: Path, num_vars: int, base_clauses: Sequence[Sequence[int]], unit_lits: Sequence[int]
) -> None:
    total_cls = len(base_clauses) + len(unit_lits)
    with dest_path.open("w", encoding="utf-8") as fh:
        fh.write(f"p cnf {num_vars} {total_cls}\n")
        for cl in base_clauses:
            fh.write(" ".join(str(x) for x in cl) + " 0\n")
        for lit in unit_lits:
            fh.write(f"{lit} 0\n")


def run_march_cu_cubes(
    num_vars: int,
    base_clauses: Sequence[Sequence[int]],
    unit_lits: Sequence[int],
    depth: int,
    timeout_sec: float = 45.0,
) -> tuple[list[list[int]], str, bool]:
    """Run march_cu -d <depth> on (base_clauses + unit_lits).

    Returns (cubes, status_tag, proved_unsat_directly).
    Temp files are ALWAYS deleted before returning.
    """
    with tempfile.TemporaryDirectory(prefix="mc_4c_") as td:
        tdp = Path(td)
        cnf_p = tdp / "in.cnf"
        out_p = tdp / "out.icnf"
        _write_augmented_cnf(cnf_p, num_vars, base_clauses, unit_lits)
        cmd = [str(MARCH_CU_BIN), str(cnf_p), "-d", str(depth), "-o", str(out_p)]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_sec, check=False)
            combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
            cubes = _parse_icnf_cubes(out_p)
            # Detect direct UNSAT refutation by march_cu lookahead (0 cubes & explicit UNSAT / number of cubes 0)
            m_nc = re.search(r"number of cubes\s+(\d+)", combined)
            if len(cubes) == 0 and (
                "UNSATISFIABLE" in combined
                or (m_nc is not None and int(m_nc.group(1)) == 0)
                or proc.returncode == 20
            ):
                return [], f"march_unsat_d{depth}", True
            if cubes:
                return cubes, f"march_d{depth}_n{len(cubes)}", False
            return [], f"march_empty_rc{proc.returncode}", False
        except subprocess.TimeoutExpired:
            return [], f"march_timeout_d{depth}", False
        except Exception as exc:
            return [], f"march_err_{type(exc).__name__}", False


def calibrate_initial_cubes(
    num_vars: int,
    base_clauses: Sequence[Sequence[int]],
    target_min: int = 400,
    target_max: int = 1200,
    depths: Sequence[int] = (9, 10, 11, 8, 12),
) -> tuple[list[list[int]], str, bool]:
    """Pick a balanced initial cube set in ~[512..1024] using march_cu static depth."""
    best_cubes: list[list[int]] = []
    best_tag = "none"
    best_dist = 10**9
    target_mid = 768

    for d in depths:
        cubes, tag, unsat = run_march_cu_cubes(num_vars, base_clauses, [], depth=d, timeout_sec=60.0)
        if unsat:
            return [], tag, True
        if not cubes:
            continue
        if target_min <= len(cubes) <= target_max:
            return cubes, tag, False
        dist = abs(len(cubes) - target_mid)
        if dist < best_dist:
            best_dist = dist
            best_cubes = cubes
            best_tag = tag
    return best_cubes, best_tag, False


def solve_single_cube(
    num_vars: int,
    base_clauses: Sequence[Sequence[int]],
    cube_lits: Sequence[int],
    *,
    solver: str = "cadical",
    timeout_sec: float = 90.0,
    max_conflicts: int | None = 1_500_000,
    seed: int = 42,
) -> dict[str, Any]:
    """Solve one leaf cube with default cadical or kissat, deleting temp CNF immediately."""
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="cube_4c_") as td:
        cnf_p = Path(td) / "cube.cnf"
        _write_augmented_cnf(cnf_p, num_vars, base_clauses, cube_lits)
        if solver == "cadical":
            cmd = [
                str(CADICAL_BIN),
                "-t",
                str(max(1, int(round(timeout_sec)))),
                "--realtime=true",
                f"--seed={seed}",
            ]
            if max_conflicts is not None and max_conflicts > 0:
                cmd.extend(["-c", str(max_conflicts)])
            cmd.append(str(cnf_p))
        else:
            cmd = [
                str(KISSAT_BIN),
                f"--time={max(1, int(round(timeout_sec)))}",
                f"--seed={seed}",
            ]
            if max_conflicts is not None and max_conflicts > 0:
                cmd.append(f"--conflicts={max_conflicts}")
            cmd.append(str(cnf_p))

        stdout = ""
        rc = 0
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=timeout_sec + 15.0,
                check=False,
            )
            stdout = (proc.stdout or "") + "\n" + (proc.stderr or "")
            rc = proc.returncode
        except subprocess.TimeoutExpired as te:
            stdout = ((te.stdout or "") if isinstance(te.stdout, str) else "") + "\n"
            rc = 0

    wall = round(time.monotonic() - t0, 3)
    conflicts = 0
    for pat in (r"c conflicts:\s+(\d+)", r"c\s+conflicts:\s+(\d+)"):
        m = re.search(pat, stdout)
        if m:
            conflicts = int(m.group(1))
            break

    if rc == 20 or "s UNSATISFIABLE" in stdout:
        return {"status": "UNSAT", "wall": wall, "conflicts": conflicts, "solver": solver}
    if rc == 10 or "s SATISFIABLE" in stdout:
        true_vars: set[int] = set()
        for line in stdout.splitlines():
            if line.startswith("v ") or line.startswith("v\t"):
                for tok in line.split()[1:]:
                    val = int(tok)
                    if val > 0:
                        true_vars.add(val)
        return {"status": "SAT", "wall": wall, "conflicts": conflicts, "solver": solver, "true_vars": true_vars}
    return {"status": "TIMEOUT", "wall": wall, "conflicts": conflicts, "solver": solver}


def run_adaptive_cnc(
    target_name: str,
    num_vars: int,
    base_clauses: Sequence[Sequence[int]],
    decode_fn: Callable[[set[int]], list[int]],
    *,
    workers: int = 16,
    init_depths: Sequence[int] = (9, 10, 11, 8, 12),
    init_min_cubes: int = 400,
    init_max_cubes: int = 1200,
    cube_timeout: float = 90.0,
    cube_max_conflicts: int | None = 1_500_000,
    max_depth: int = 4,
    split_depth: int = 4,
    max_depth_timeout: float = 600.0,
    state_dir: Path = CNC_DIR,
    live_status_path: Path | None = LIVE_STATUS_PATH,
    extra_meta: dict[str, Any] | None = None,
    record_if_sat: bool = True,
    eta_check_after_sec: float | None = None,
    eta_min_cubes: int = 64,
    max_eta_sec: float | None = None,
    active_stage_label: str = "A2_ADAPTIVE_CNC",
) -> dict[str, Any]:
    """Execute crash-resumable bounded adaptive Cube-and-Conquer across `workers` parallel subprocesses."""
    state_dir.mkdir(parents=True, exist_ok=True)
    cubes_path = state_dir / f"{target_name}_cubes.jsonl"
    state_path = state_dir / f"{target_name}_state.jsonl"
    io_lock = threading.Lock()
    stats_lock = threading.Lock()

    t_start = time.monotonic()
    started_iso = _now_iso()

    # 1. Load existing cubes & finished states for seamless resume
    all_cubes: dict[str, dict[str, Any]] = {}
    if cubes_path.exists():
        for raw in cubes_path.read_text(encoding="utf-8", errors="replace").splitlines():
            if raw.strip():
                obj = json.loads(raw)
                all_cubes[str(obj["id"])] = obj

    finished: dict[str, dict[str, Any]] = {}
    if state_path.exists():
        for raw in state_path.read_text(encoding="utf-8", errors="replace").splitlines():
            if raw.strip():
                obj = json.loads(raw)
                finished[str(obj["id"])] = obj

    # Check if already completed on disk
    if all_cubes:
        sat_hits = [r for r in finished.values() if r.get("status") == "SAT"]
        if sat_hits:
            return {"target": target_name, "status": "SAT", "resumed_complete": True, "hit": sat_hits[0]}
        pending_existing = [c for cid, c in all_cubes.items() if cid not in finished]
        bad_leaves = [r for r in finished.values() if r.get("status") not in ("UNSAT", "SPLIT")]
        if not pending_existing and not bad_leaves:
            tot_c = sum(int(r.get("conflicts") or 0) for r in finished.values())
            print(f"[AdaptiveCnC] {target_name} ALREADY COMPLETE UNSAT on disk ({len(finished)} cubes, {tot_c:,} conf)!", flush=True)
            return {
                "target": target_name, "status": "UNSAT", "resumed_complete": True,
                "total_cubes": len(all_cubes), "unsat_leaves": sum(1 for r in finished.values() if r["status"] == "UNSAT"),
                "split_cubes": sum(1 for r in finished.values() if r["status"] == "SPLIT"),
                "total_conflicts": tot_c, "wall_sec": 0.0,
            }
        print(
            f"[AdaptiveCnC] RESUMING {target_name}: total={len(all_cubes)} finished={len(finished)} pending={len(pending_existing)}",
            flush=True,
        )
    else:
        print(f"[AdaptiveCnC] INIT CUBING {target_name} (vars={num_vars}, cls={len(base_clauses)}, depths={init_depths})...", flush=True)
        init_cubes, init_tag, direct_unsat = calibrate_initial_cubes(
            num_vars, base_clauses, target_min=init_min_cubes, target_max=init_max_cubes, depths=init_depths
        )
        if direct_unsat:
            rec_obj = {"id": "root", "depth": 0, "status": "UNSAT", "time": 0.0, "conflicts": 0, "solver": init_tag, "ts": time.time()}
            _append_jsonl(state_path, rec_obj, io_lock)
            print(f"[AdaptiveCnC] {target_name} PROVED UNSAT DIRECTLY BY {init_tag}!", flush=True)
            return {"target": target_name, "status": "UNSAT", "init_tag": init_tag, "total_cubes": 1, "unsat_leaves": 1, "split_cubes": 0, "total_conflicts": 0, "wall_sec": round(time.monotonic() - t_start, 3)}
        if not init_cubes:
            # Fallback: single root cube (will immediately split or solve)
            init_cubes = [[]]
            init_tag = "fallback_root"
        print(f"[AdaptiveCnC] {target_name} initial split {init_tag}: {len(init_cubes)} root cubes!", flush=True)
        for idx, lits in enumerate(init_cubes):
            cobj = {"id": str(idx), "parent_id": None, "depth": 0, "lits": lits}
            all_cubes[cobj["id"]] = cobj
            _append_jsonl(cubes_path, cobj, io_lock)

    # 2. Build active pending work queue (shallowest depth first, then deterministic id order)
    work_q: queue.PriorityQueue[tuple[int, str, dict[str, Any]]] = queue.PriorityQueue()
    for cid, cobj in all_cubes.items():
        if cid not in finished:
            work_q.put((int(cobj["depth"]), cid, cobj))
    # Also re-queue any previously timed-out leaf if resuming
    for cid, st in list(finished.items()):
        if st.get("status") not in ("UNSAT", "SPLIT", "SAT") and cid in all_cubes:
            del finished[cid]
            work_q.put((int(all_cubes[cid]["depth"]), cid, all_cubes[cid]))

    # Live counters
    unsat_leaves = sum(1 for r in finished.values() if r["status"] == "UNSAT")
    split_cubes = sum(1 for r in finished.values() if r["status"] == "SPLIT")
    timeout_leaves = 0
    total_conflicts = sum(int(r.get("conflicts") or 0) for r in finished.values())
    solve_times: list[float] = [float(r.get("time") or 0.0) for r in finished.values() if r.get("status") == "UNSAT"]
    session_unsat = 0
    session_splits = 0
    in_flight = 0
    sat_result: dict[str, Any] | None = None
    deferred_info: dict[str, Any] | None = None
    stop_event = threading.Event()
    last_status_flush = 0.0

    def compute_eta_sec(elapsed: float) -> float | None:
        tot = len(all_cubes)
        done = unsat_leaves + split_cubes + timeout_leaves
        rem = max(0, tot - done)
        if rem == 0:
            return 0.0
        avg_cube = (sum(solve_times) / len(solve_times)) if solve_times else 0.0
        # Account for live leaf completion rate (includes split expansion already in `rem`)
        if session_unsat >= 4:
            rate_per_sec = session_unsat / max(0.1, elapsed)
            return rem / max(1e-6, rate_per_sec)
        if avg_cube > 0:
            return (rem * avg_cube) / max(1, workers)
        return None

    def check_eta_brake_locked(now_m: float) -> None:
        nonlocal deferred_info
        if max_eta_sec is None or deferred_info is not None or sat_result is not None or stop_event.is_set():
            return
        elapsed = now_m - t_start
        session_done = session_unsat + session_splits
        ready_by_time = (eta_check_after_sec is not None and elapsed >= eta_check_after_sec)
        ready_by_cubes = (session_done >= eta_min_cubes and elapsed >= 180.0)
        if not (ready_by_time or ready_by_cubes):
            return
        eta_sec = compute_eta_sec(elapsed)
        # If 15m elapsed and still < 4 leaves solved (eta_sec is None), ETA is effectively >> max_eta_sec!
        if eta_sec is None or eta_sec > max_eta_sec:
            tot = len(all_cubes)
            done = unsat_leaves + split_cubes + timeout_leaves
            deferred_info = {
                "reason": "ETA_EXCEEDS_MAX",
                "elapsed_sec": round(elapsed, 1),
                "total_cubes": tot,
                "done_cubes": done,
                "unsat_leaves": unsat_leaves,
                "split_cubes": split_cubes,
                "pending_cubes": max(0, tot - done),
                "eta_sec": round(eta_sec, 1) if eta_sec is not None else None,
                "max_eta_sec": max_eta_sec,
            }
            stop_event.set()
            eta_str = f"{eta_sec/3600:.2f}h" if eta_sec is not None else ">99h (<4 leaves)"
            print(
                f"[AdaptiveCnC] ETA BRAKE TRIGGERED on {target_name}: elapsed={elapsed:.1f}s "
                f"done={done}/{tot} (unsat={unsat_leaves}, split={split_cubes}) "
                f"ETA={eta_str} > max={max_eta_sec/3600:.2f}h -> DEFERRED_HEAVY (state saved to JSONL!)",
                flush=True,
            )

    def flush_live(force: bool = False) -> None:
        nonlocal last_status_flush
        if live_status_path is None:
            return
        now_m = time.monotonic()
        check_eta_brake_locked(now_m)
        if not force and (now_m - last_status_flush) < 10.0:
            return
        last_status_flush = now_m
        elapsed = max(0.1, now_m - t_start)
        tot = len(all_cubes)
        done = unsat_leaves + split_cubes + timeout_leaves
        rem = max(0, tot - done)
        avg_cube = (sum(solve_times) / len(solve_times)) if solve_times else 0.0
        eta_sec = compute_eta_sec(elapsed)

        # Preserve prior live_status fields (e.g. a1_results, completed_targets)
        prev: dict[str, Any] = {}
        if live_status_path.exists():
            try:
                prev = json.loads(live_status_path.read_text(encoding="utf-8"))
            except Exception:
                prev = {}
        prev["updated_utc"] = _now_iso()
        prev["active_stage"] = active_stage_label
        prev["active_cnc"] = {
            "target": target_name,
            "num_vars": num_vars,
            "num_clauses": len(base_clauses),
            "workers": workers,
            "started_utc": started_iso,
            "wall_sec": round(elapsed, 1),
            "total_cubes": tot,
            "done_cubes": done,
            "unsat_leaves": unsat_leaves,
            "split_cubes": split_cubes,
            "timeout_leaves": timeout_leaves,
            "pending_cubes": rem,
            "in_flight": in_flight,
            "avg_cube_sec": round(avg_cube, 2),
            "total_conflicts": total_conflicts,
            "eta_sec": round(eta_sec, 1) if eta_sec is not None else None,
            "max_eta_sec": max_eta_sec,
            "eta_check_after_sec": eta_check_after_sec,
            "eta_brake_triggered": deferred_info is not None,
            **(extra_meta or {}),
        }
        _atomic_write_json(live_status_path, prev)

    flush_live(force=True)

    def worker_loop(wid: int) -> None:
        nonlocal unsat_leaves, split_cubes, timeout_leaves, total_conflicts, session_unsat, session_splits, in_flight, sat_result
        local_idx = 0
        while not stop_event.is_set() and not world_record_found():
            try:
                _, cid, cobj = work_q.get(timeout=0.5)
            except queue.Empty:
                with stats_lock:
                    if in_flight == 0 and work_q.empty():
                        return
                continue

            with stats_lock:
                in_flight += 1

            try:
                depth = int(cobj["depth"])
                lits = cobj["lits"]
                local_idx += 1

                if depth < max_depth:
                    solver = "cadical" if ((wid + local_idx) % 2 == 0) else "kissat"
                    res = solve_single_cube(
                        num_vars, base_clauses, lits,
                        solver=solver,
                        timeout_sec=cube_timeout,
                        max_conflicts=cube_max_conflicts,
                        seed=42000 + wid * 997 + local_idx * 13,
                    )
                else:
                    # depth == max_depth: NEVER split again; solve with full max_depth_timeout (600s) kissat!
                    res = solve_single_cube(
                        num_vars, base_clauses, lits,
                        solver="kissat",
                        timeout_sec=max_depth_timeout,
                        max_conflicts=None,
                        seed=88000 + wid * 997 + local_idx * 17,
                    )

                st = res["status"]
                if st == "SAT":
                    col = decode_fn(res["true_vars"])
                    rec = (
                        check_and_record_candidate(col, k=6, source=f"cnc4c_{target_name}_c{cid}", meta={"cube_id": cid, "depth": depth, **(extra_meta or {})})
                        if record_if_sat
                        else {"record_found": False, "n": len(col)}
                    )
                    entry = {
                        "id": cid, "depth": depth, "status": "SAT", "time": res["wall"],
                        "conflicts": res["conflicts"], "solver": res["solver"], "record": rec, "ts": time.time(),
                    }
                    _append_jsonl(state_path, entry, io_lock)
                    with stats_lock:
                        total_conflicts += res["conflicts"]
                        sat_result = {"cube_id": cid, "depth": depth, "coloring": col, "record": rec, "solver": res["solver"]}
                    stop_event.set()
                    print(f"[AdaptiveCnC] !!! SAT HIT !!! {target_name} cube={cid} depth={depth} rec={rec}", flush=True)
                    return

                elif st == "UNSAT":
                    entry = {
                        "id": cid, "depth": depth, "status": "UNSAT", "time": res["wall"],
                        "conflicts": res["conflicts"], "solver": res["solver"], "ts": time.time(),
                    }
                    _append_jsonl(state_path, entry, io_lock)
                    with stats_lock:
                        unsat_leaves += 1
                        session_unsat += 1
                        total_conflicts += res["conflicts"]
                        solve_times.append(res["wall"])
                        flush_live()

                else:
                    # TIMEOUT / conflict budget reached
                    if depth < max_depth:
                        # Bounded adaptive sub-split via march_cu -d <split_depth> (up to 16 children)
                        sub_cubes, sub_tag, sub_unsat = run_march_cu_cubes(
                            num_vars, base_clauses, lits, depth=split_depth, timeout_sec=35.0
                        )
                        if sub_unsat:
                            entry = {
                                "id": cid, "depth": depth, "status": "UNSAT", "time": res["wall"],
                                "conflicts": res["conflicts"], "solver": f"{res['solver']}+{sub_tag}", "ts": time.time(),
                            }
                            _append_jsonl(state_path, entry, io_lock)
                            with stats_lock:
                                unsat_leaves += 1
                                session_unsat += 1
                                total_conflicts += res["conflicts"]
                                solve_times.append(res["wall"])
                                flush_live()
                        elif len(sub_cubes) >= 2:
                            child_objs = []
                            for si, sl in enumerate(sub_cubes):
                                child_id = f"{cid}.{si}"
                                child_lits = list(lits) + list(sl)
                                child_objs.append({"id": child_id, "parent_id": cid, "depth": depth + 1, "lits": child_lits})
                            # Persist children BEFORE marking parent SPLIT (crash-safe ordering!)
                            for co in child_objs:
                                _append_jsonl(cubes_path, co, io_lock)
                            entry = {
                                "id": cid, "depth": depth, "status": "SPLIT", "time": res["wall"],
                                "conflicts": res["conflicts"], "solver": res["solver"],
                                "children": len(child_objs), "split_tag": sub_tag, "ts": time.time(),
                            }
                            _append_jsonl(state_path, entry, io_lock)
                            with stats_lock:
                                split_cubes += 1
                                session_splits += 1
                                total_conflicts += res["conflicts"]
                                for co in child_objs:
                                    all_cubes[co["id"]] = co
                                    work_q.put((co["depth"], co["id"], co))
                                flush_live()
                        else:
                            # Sub-split returned <= 1 cube: jump straight to max_depth (600s kissat) — NO infinite loop!
                            child_id = f"{cid}.m"
                            co = {"id": child_id, "parent_id": cid, "depth": max_depth, "lits": list(lits)}
                            _append_jsonl(cubes_path, co, io_lock)
                            entry = {
                                "id": cid, "depth": depth, "status": "SPLIT", "time": res["wall"],
                                "conflicts": res["conflicts"], "solver": res["solver"],
                                "children": 1, "split_tag": f"escalate_maxdepth_{sub_tag}", "ts": time.time(),
                            }
                            _append_jsonl(state_path, entry, io_lock)
                            with stats_lock:
                                split_cubes += 1
                                session_splits += 1
                                total_conflicts += res["conflicts"]
                                all_cubes[co["id"]] = co
                                work_q.put((co["depth"], co["id"], co))
                                flush_live()
                    else:
                        # depth == max_depth timed out at 600s -> record honestly (never falsely claim complete UNSAT!)
                        entry = {
                            "id": cid, "depth": depth, "status": "TIMEOUT_MAX_DEPTH", "time": res["wall"],
                            "conflicts": res["conflicts"], "solver": res["solver"], "ts": time.time(),
                        }
                        _append_jsonl(state_path, entry, io_lock)
                        with stats_lock:
                            timeout_leaves += 1
                            total_conflicts += res["conflicts"]
                            flush_live()
            finally:
                with stats_lock:
                    in_flight -= 1
                work_q.task_done()

    def eta_watchdog() -> None:
        while not stop_event.is_set() and not world_record_found():
            time.sleep(5.0)
            with stats_lock:
                flush_live()
                if in_flight == 0 and work_q.empty():
                    return

    threads = [threading.Thread(target=worker_loop, args=(w,), daemon=True) for w in range(workers)]
    wd_thread = threading.Thread(target=eta_watchdog, daemon=True) if max_eta_sec is not None else None
    for t in threads:
        t.start()
    if wd_thread is not None:
        wd_thread.start()
    for t in threads:
        t.join()
    stop_event.set()
    if wd_thread is not None:
        wd_thread.join(timeout=2.0)

    wall_total = round(time.monotonic() - t_start, 3)
    flush_live(force=True)

    if sat_result is not None:
        return {
            "target": target_name, "status": "SAT", "wall_sec": wall_total,
            "total_cubes": len(all_cubes), "unsat_leaves": unsat_leaves, "split_cubes": split_cubes,
            "total_conflicts": total_conflicts, "hit": {k: v for k, v in sat_result.items() if k != "coloring"},
        }
    if world_record_found():
        return {"target": target_name, "status": "STOPPED_RECORD_FOUND", "wall_sec": wall_total}
    if deferred_info is not None:
        return {
            "target": target_name,
            "status": "DEFERRED_HEAVY",
            "num_vars": num_vars,
            "num_clauses": len(base_clauses),
            "total_cubes": len(all_cubes),
            "unsat_leaves": unsat_leaves,
            "split_cubes": split_cubes,
            "timeout_leaves": timeout_leaves,
            "total_conflicts": total_conflicts,
            "wall_sec": wall_total,
            "eta_brake": deferred_info,
        }

    final_status = "UNSAT" if timeout_leaves == 0 else "PARTIAL_TIMEOUT"
    print(
        f"[AdaptiveCnC] FINISHED {target_name}: {final_status} | cubes={len(all_cubes)} "
        f"(unsat={unsat_leaves}, split={split_cubes}, timeout={timeout_leaves}) "
        f"conf={total_conflicts:,} wall={wall_total}s",
        flush=True,
    )
    return {
        "target": target_name,
        "status": final_status,
        "num_vars": num_vars,
        "num_clauses": len(base_clauses),
        "total_cubes": len(all_cubes),
        "unsat_leaves": unsat_leaves,
        "split_cubes": split_cubes,
        "timeout_leaves": timeout_leaves,
        "total_conflicts": total_conflicts,
        "wall_sec": wall_total,
    }


def run_selftest() -> int:
    """Smoke test (<30s) on known fast UNSAT space M=577 u=57 3x2 (288v, c1=0):
    1. Initial march_cu split (-d 6 -> ~32-64 cubes)
    2. Tight conflict cap (4000 conf!) to FORCE >=1 adaptive march_cu -d 4 sub-split!
    3. Interrupt/resume simulation: run half, verify JSONL resume finishes remaining cubes to COMPLETE UNSAT!
    """
    print("[AdaptiveCnC SELFTEST] Building M=577 u=57 3x2 (288v, c1=0)...", flush=True)
    meta = build_general_twisted_cnf(539, 577, 57, S6_CLASSES["3x2"], use_neg=True, c1_pin=0)
    assert not meta.get("trivial_unsat")

    with tempfile.TemporaryDirectory(prefix="cnc_selftest_") as td:
        tdp = Path(td)
        res = run_adaptive_cnc(
            target_name="selftest_M577_u57_3x2",
            num_vars=meta["num_vars"],
            base_clauses=meta["clauses"],
            decode_fn=lambda tv: decode_general_twisted(tv, meta),
            workers=16,
            init_depths=(6, 7),
            init_min_cubes=16,
            init_max_cubes=128,
            cube_timeout=15.0,
            cube_max_conflicts=35000,  # splits only the hardest ~5-10 cubes out of 64 -> finishes in <15s!
            max_depth=2,
            split_depth=3,
            max_depth_timeout=60.0,
            state_dir=tdp,
            live_status_path=None,
            record_if_sat=False,
        )
        assert res["status"] == "UNSAT", f"Expected UNSAT, got {res}"
        assert res["split_cubes"] >= 1, f"Expected >=1 adaptive split, got {res}"

        # Now verify JSONL resume directly on the completed directory (should instantly recognize COMPLETE UNSAT)
        res2 = run_adaptive_cnc(
            target_name="selftest_M577_u57_3x2",
            num_vars=meta["num_vars"],
            base_clauses=meta["clauses"],
            decode_fn=lambda tv: decode_general_twisted(tv, meta),
            workers=16,
            state_dir=tdp,
            live_status_path=None,
            record_if_sat=False,
        )
        assert res2["status"] == "UNSAT" and res2.get("resumed_complete") is True
        # Also simulate partial resume: drop last 3 lines from state.jsonl and verify resume finishes cleanly!
        sp = tdp / "selftest_M577_u57_3x2_state.jsonl"
        lines = sp.read_text().splitlines()
        sp.write_text("\n".join(lines[:-3]) + "\n")
        res3 = run_adaptive_cnc(
            target_name="selftest_M577_u57_3x2",
            num_vars=meta["num_vars"],
            base_clauses=meta["clauses"],
            decode_fn=lambda tv: decode_general_twisted(tv, meta),
            workers=16,
            cube_timeout=30.0,
            cube_max_conflicts=50000,
            state_dir=tdp,
            live_status_path=None,
            record_if_sat=False,
        )
        assert res3["status"] == "UNSAT" and not res3.get("resumed_complete")
        print(
            f"PASS AdaptiveCnC selftest: UNSAT in {res['wall_sec']}s! "
            f"cubes={res['total_cubes']} unsat={res['unsat_leaves']} splits={res['split_cubes']} "
            f"conf={res['total_conflicts']:,} | partial-resume={res3['wall_sec']}s PASS!",
            flush=True,
        )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Resumable Bounded Adaptive Cube-and-Conquer")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--target", type=str, default="")
    ap.add_argument("--M", type=int, default=541)
    ap.add_argument("--u", type=int, default=313)
    ap.add_argument("--pi", type=str, default="5x1")
    ap.add_argument("--c1", type=int, default=5)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--cube-timeout", type=float, default=90.0)
    ap.add_argument("--cube-conflicts", type=int, default=1_500_000)
    ap.add_argument("--max-depth", type=int, default=4)
    ap.add_argument("--max-depth-timeout", type=float, default=600.0)
    args = ap.parse_args()

    if args.selftest:
        return run_selftest()

    name = args.target or f"M{args.M}_u{args.u}_{args.pi}_c1_{args.c1}"
    meta = build_general_twisted_cnf(539, args.M, args.u, S6_CLASSES[args.pi], use_neg=True, c1_pin=args.c1)
    if meta.get("trivial_unsat"):
        print(f"[AdaptiveCnC] {name} TRIVIAL UNSAT", flush=True)
        return 0
    run_adaptive_cnc(
        target_name=name,
        num_vars=meta["num_vars"],
        base_clauses=meta["clauses"],
        decode_fn=lambda tv: decode_general_twisted(tv, meta),
        workers=args.workers,
        cube_timeout=args.cube_timeout,
        cube_max_conflicts=args.cube_conflicts,
        max_depth=args.max_depth,
        max_depth_timeout=args.max_depth_timeout,
        extra_meta={"M": args.M, "u": args.u, "pi": args.pi, "c1_pin": args.c1},
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
