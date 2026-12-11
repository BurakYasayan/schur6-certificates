#!/usr/bin/env python3
"""Front 1 Block 6: Exhaustive Anti-Palindromic & Higher-Order S_6 Twisted Symmetry Scanner + PaInleSS/CnC Assault!

Key Mathematical Discovery:
  1. In ordinary palindromes c(M-x) = c(x), every center-symmetric pair (y, M-y) has c(y) = c(M-y),
     creating massive pressure on small differences d = (M-y) - y (the EXACT cause of all 8 non-2x=z
     c=1 traps: (2,274,276), (6,270,276), (7,270,277), (2,271,273), etc.!).
  2. In COLOR-SWAPPING ANTI-PALINDROMES c(M-x) = tau(c(x)) (tau an involution in S_6: 2x1, 2x2, 2x3),
     c(y) != c(M-y) for all swapped colors -> ALL center-symmetric triples (d, y, M-y) vanish automatically,
     AND (180, 360) at M=540 is never monochromatic!
  3. Similarly, multiplicative twisted spaces c(u*x mod M) = pi(c(x)) with use_neg=False where u^(ord/2) = -1
     induce ANTI-PALINDROMIC symmetry c(M-x) = pi^(ord/2)(c(x)) across ALL 11 S_6 conjugacy classes
     (including previously untested 4x1_2c=(0123)(45) and 3_2_1=(012)(34)(5) and ord(u) up to 20!).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Sequence

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from front1_cnc_painless import solve_cnf_painless
from record_guard import check_and_record_candidate, world_record_found
from sat_common import PROJECT_ROOT, find_schur_conflicts, solve_clauses, write_dimacs
from sat_twist import build_twisted_orbits, find_interesting_multipliers, perm_inv, perm_order

S6_CLASSES: dict[str, tuple[int, ...]] = {
    "id":     (0, 1, 2, 3, 4, 5),
    "2x1":    (1, 0, 2, 3, 4, 5),
    "2x2":    (1, 0, 3, 2, 4, 5),
    "2x3":    (1, 0, 3, 2, 5, 4),
    "3x1":    (1, 2, 0, 3, 4, 5),
    "3x2":    (1, 2, 0, 4, 5, 3),
    "4x1_2":  (1, 2, 3, 0, 4, 5),
    "4x1_2c": (1, 2, 3, 0, 5, 4),
    "5x1":    (1, 2, 3, 4, 0, 5),
    "6x1":    (1, 2, 3, 4, 5, 0),
    "3_2_1":  (1, 2, 0, 4, 3, 5),
}


def append_log(log_path: Path, entry: dict[str, Any]) -> None:
    log_path.parent.mkdir(parents=True, exist_ok=True)
    with log_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(entry) + "\n")


def wlog_c1_reps_for_pi(pi: Sequence[int], allowed_c1: Sequence[int]) -> list[int]:
    k = len(pi)
    visited = [False] * k
    by_len: dict[int, list[int]] = {}
    for c in range(k):
        if visited[c]:
            continue
        cyc = []
        cur = c
        while not visited[cur]:
            visited[cur] = True
            cyc.append(cur)
            cur = pi[cur]
        by_len.setdefault(len(cyc), []).extend(cyc)
    al_set = set(allowed_c1)
    reps: list[int] = []
    for length in sorted(by_len.keys(), reverse=True):
        cands = [c for c in sorted(by_len[length]) if c in al_set]
        if cands:
            reps.append(cands[0])
    return reps


def build_general_twisted_cnf(
    N: int, M: int, u: int, pi: Sequence[int], use_neg: bool = False, c1_pin: int | None = None
) -> dict[str, Any]:
    K = len(pi)
    rep_of_x, perm_of_x, allowed_of_rep, stats = build_twisted_orbits(
        N, M, u, pi, use_neg=use_neg, decouple_singular=True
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
    for x in range(1, N // 2 + 1):
        for y in range(x, N - x + 1):
            z = x + y
            for c in range(K):
                lits = sorted({-var_x(x, c), -var_x(y, c), -var_x(z, c)})
                key = tuple(lits)
                if key not in seen:
                    seen.add(key)
                    clauses.append(lits)

    return {
        "trivial_unsat": False,
        "N": N, "K": K, "M": M, "u": u, "use_neg": use_neg,
        "num_vars": num_reps * K,
        "num_clauses": len(clauses),
        "clauses": clauses,
        "rep_of_x": rep_of_x,
        "inv_perms": inv_perms,
        "allowed_of_rep": allowed_of_rep,
        "stats": stats,
    }


def decode_general_twisted(true_vars: set[int], meta: dict[str, Any]) -> list[int]:
    N, K = meta["N"], meta["K"]
    rep_of_x, inv_perms = meta["rep_of_x"], meta["inv_perms"]
    col = []
    for x in range(1, N + 1):
        chosen = next(c + 1 for c in range(K) if (rep_of_x[x] * K + inv_perms[x][c] + 1) in true_vars)
        col.append(chosen)
    return col


def enumerate_new_spaces(min_vars: int = 90, max_vars: int = 580) -> list[dict[str, Any]]:
    cands = []
    seen = set()
    for M in [541, 542, 545, 547, 557, 563, 569, 571, 577, 587, 593, 601, 607, 613]:
        for u, ord_u, hits_neg in find_interesting_multipliers(M, max_order=20):
            if ord_u < 4:
                continue
            for pn, pi in S6_CLASSES.items():
                po = perm_order(pi)
                if ord_u % po != 0:
                    continue
                for use_neg in (False, True):
                    rep, perm, al, st = build_twisted_orbits(539, M, u, pi, use_neg=use_neg, decouple_singular=True)
                    if st["empty_reps"] > 0:
                        continue
                    nv = st["num_reps"] * 6
                    if not (min_vars <= nv <= max_vars):
                        continue
                    key = (M, ord_u, pn, use_neg, nv)
                    if key in seen:
                        continue
                    seen.add(key)
                    anti = False
                    if not use_neg and hits_neg:
                        cur = tuple(range(6))
                        for _ in range(ord_u // 2):
                            cur = tuple(pi[c] for c in cur)
                        anti = (cur != tuple(range(6)))
                    cands.append({
                        "M": M, "u": u, "ord_u": ord_u, "pi_name": pn,
                        "use_neg": use_neg, "anti_pal": anti, "num_vars": nv,
                    })
    cands.sort(key=lambda d: (d["num_vars"], not d["anti_pal"], d["M"], d["pi_name"]))
    return cands


def screen_one(c: dict[str, Any], timeout_sec: float = 3.0) -> dict[str, Any]:
    pi = S6_CLASSES[c["pi_name"]]
    meta = build_general_twisted_cnf(539, c["M"], c["u"], pi, use_neg=c["use_neg"], c1_pin=None)
    if meta.get("trivial_unsat"):
        return {**c, "status": "UNSAT", "conflicts": 0, "wall_sec": 0.0}
    res = solve_clauses(meta["num_vars"], meta["clauses"], solver="kissat_sat", timeout_sec=timeout_sec, seed=42)
    out = {
        **c, "num_clauses": meta["num_clauses"], "status": res["status"],
        "conflicts": res.get("conflicts", 0), "wall_sec": round(res.get("wall_time_sec", 0.0), 3),
    }
    if res["status"] == "SAT":
        col = decode_general_twisted(res["true_vars"], meta)
        rec = check_and_record_candidate(col, k=6, source=f"screen_tw_M{c['M']}_u{c['u']}_{c['pi_name']}", meta=out)
        out["record"] = rec
    return out


def selftest_antipal() -> int:
    # Verify anti-palindrome works on S(4)=44 (4 colors, tau=(01)(23), M=45) and S(5)=160 (5 colors, tau=(01)(23)(4), M=161)!
    for label, N, M, pi in [
        ("S4_44_M45_tau2x2",   44,  45, (1, 0, 3, 2)),
        ("S5_160_M161_tau2x1", 160, 161, (1, 0, 2, 3, 4)),
        ("S5_160_M161_tau2x2", 160, 161, (1, 0, 3, 2, 4)),
    ]:
        meta = build_general_twisted_cnf(N, M, M - 1, pi, use_neg=False, c1_pin=0)
        res = solve_clauses(meta["num_vars"], meta["clauses"], solver="kissat_sat", timeout_sec=10.0, seed=42)
        confs = -1
        if res["status"] == "SAT":
            col = decode_general_twisted(res["true_vars"], meta)
            confs = len(find_schur_conflicts(col))
        print(f"ANTIPAL_TEST {label}: status={res['status']} vars={meta['num_vars']} cls={meta['num_clauses']} conf={res.get('conflicts',0)} wall={res.get('wall_time_sec',0):.3f}s verify_confs={confs}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Anti-Palindromic & Higher-Order S_6 Twisted Space Screener + PaInleSS")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--screen", action="store_true")
    ap.add_argument("--screen-timeout", type=float, default=3.0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--painless-cpus", type=int, default=8)
    ap.add_argument("--painless-timeout", type=float, default=420.0)
    ap.add_argument("--log-jsonl", type=str, default="logs/wave_b/front1_antipal.jsonl")
    args = ap.parse_args()

    if args.selftest:
        return selftest_antipal()

    log_path = PROJECT_ROOT / args.log_jsonl
    if args.screen:
        cands = enumerate_new_spaces(90, 580)
        print(f"[AntiPalScreen] Screening {len(cands)} spaces ({args.screen_timeout}s each, {args.workers} workers)...", flush=True)
        survivors = []
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
            futs = [ex.submit(screen_one, c, args.screen_timeout) for c in cands]
            for fut in concurrent.futures.as_completed(futs):
                r = fut.result()
                append_log(log_path, r)
                if r["status"] == "SAT":
                    print(f"[AntiPalScreen] SAT HIT!! {r}", flush=True)
                    return 0
                if r["status"] == "TIMEOUT":
                    survivors.append(r)
        survivors.sort(key=lambda d: (d["num_vars"], not d["anti_pal"], d["M"]))
        print(f"[AntiPalScreen] DONE: {len(cands)} tested, {len(cands)-len(survivors)} UNSAT, {len(survivors)} SURVIVORS!", flush=True)
        for s in survivors[:30]:
            print(f"  SURV: vars={s['num_vars']:3d} M={s['M']} u={s['u']:3d} ord={s['ord_u']:2d} pi={s['pi_name']:7s} neg={str(s['use_neg']):5s} anti={s['anti_pal']} conf={s['conflicts']:,}", flush=True)
        return 0

    # Full 8-core PaInleSS run on pure anti-palindromes + smallest open anti-palindromic twisted spaces!
    # First run fast 2.5s screen with 8 workers (~45s total) to collect the EXACT smallest open survivors!
    cands = enumerate_new_spaces(90, 560)
    print(f"[F1-B6] Phase 1: Screening {len(cands)} anti-palindromic & S_6 twisted spaces (2.5s x 8 cores)...", flush=True)
    survivors = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.painless_cpus) as ex:
        futs = [ex.submit(screen_one, c, 2.5) for c in cands]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            append_log(log_path, r)
            if r["status"] == "SAT":
                print(f"[F1-B6] SCREEN SAT HIT!! {r}", flush=True)
                return 0
            if r["status"] == "TIMEOUT":
                survivors.append(r)
    survivors.sort(key=lambda d: (not d["anti_pal"], d["num_vars"], d["M"]))
    print(f"[F1-B6] Screen complete: {len(cands)-len(survivors)} UNSAT, {len(survivors)} OPEN survivors!", flush=True)

    # Phase 2: 8-core PaInleSS on top 5 smallest OPEN anti-palindromic / new-class twisted spaces!
    for idx, s in enumerate(survivors[:5]):
        if world_record_found():
            return 0
        pi = S6_CLASSES[s["pi_name"]]
        meta = build_general_twisted_cnf(539, s["M"], s["u"], pi, use_neg=s["use_neg"], c1_pin=None)
        if meta.get("trivial_unsat"):
            continue
        stage = f"B6_tw_M{s['M']}_u{s['u']}_{s['pi_name']}_{'anti' if s['anti_pal'] else 'pal'}"
        mix = "kc" if idx % 2 == 0 else "kcl"
        print(
            f"[PaInleSS-B6] START {stage} vars={meta['num_vars']} cls={meta['num_clauses']} "
            f"anti={s['anti_pal']} cpus={args.painless_cpus} t={args.painless_timeout}s",
            flush=True,
        )
        with tempfile.TemporaryDirectory(prefix="pl_b6_") as td:
            cnf = Path(td) / "b6.cnf"
            write_dimacs(cnf, meta["num_vars"], meta["clauses"])
            res = solve_cnf_painless(cnf, cpus=args.painless_cpus, timeout_sec=args.painless_timeout, solver_mix=mix)
        out = {
            "stage": stage, **s, "num_clauses": meta["num_clauses"],
            "cpus": args.painless_cpus, "status": res["status"], "wall_sec": res["wall_sec"], "ts": time.time(),
        }
        if res["status"] == "SAT":
            col = decode_general_twisted(res["true_vars"], meta)
            rec = check_and_record_candidate(col, k=6, source=f"pl_{stage}", meta=out)
            out["record"] = rec
            print(f"[PaInleSS-B6] SAT HIT!! {stage} rec={rec}", flush=True)
            append_log(PROJECT_ROOT / "logs/wave_b/front1_results.jsonl", out)
            return 0
        print(f"[PaInleSS-B6] DONE {stage}: {res['status']} wall={res['wall_sec']}s", flush=True)
        append_log(PROJECT_ROOT / "logs/wave_b/front1_results.jsonl", out)

    # Phase 3: 8-core PaInleSS on pure Color-Swapping Anti-Palindromes (c(M-x) = tau(c(x)), 1,620 vars!)
    antipal_jobs = [
        ("B6_antipal_M540_tau2x3", 540, "2x3", "kc",  420.0),
        ("B6_antipal_M540_tau2x2", 540, "2x2", "kcl", 420.0),
        ("B6_antipal_M541_tau2x3", 541, "2x3", "kc",  420.0),
        ("B6_antipal_M541_tau2x2", 541, "2x2", "kcl", 420.0),
    ]
    for st, M, tn, mix, tl in antipal_jobs:
        if world_record_found():
            return 0
        pi = S6_CLASSES[tn]
        meta = build_general_twisted_cnf(539, M, M - 1, pi, use_neg=False, c1_pin=0)
        if meta.get("trivial_unsat"):
            continue
        print(f"[PaInleSS-B6] START {st} M={M} tau={tn} vars={meta['num_vars']} cls={meta['num_clauses']} t={tl}s", flush=True)
        with tempfile.TemporaryDirectory(prefix="pl_ap_") as td:
            cnf = Path(td) / "ap.cnf"
            write_dimacs(cnf, meta["num_vars"], meta["clauses"])
            res = solve_cnf_painless(cnf, cpus=args.painless_cpus, timeout_sec=tl, solver_mix=mix)
        out = {
            "stage": st, "M": M, "tau": tn, "num_vars": meta["num_vars"], "num_clauses": meta["num_clauses"],
            "cpus": args.painless_cpus, "status": res["status"], "wall_sec": res["wall_sec"], "ts": time.time(),
        }
        if res["status"] == "SAT":
            col = decode_general_twisted(res["true_vars"], meta)
            rec = check_and_record_candidate(col, k=6, source=f"pl_{st}", meta=out)
            out["record"] = rec
            print(f"[PaInleSS-B6] SAT HIT!! {st} rec={rec}", flush=True)
            append_log(PROJECT_ROOT / "logs/wave_b/front1_results.jsonl", out)
            return 0
        print(f"[PaInleSS-B6] DONE {st}: {res['status']} wall={res['wall_sec']}s", flush=True)
        append_log(PROJECT_ROOT / "logs/wave_b/front1_results.jsonl", out)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
