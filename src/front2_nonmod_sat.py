#!/usr/bin/env python3
"""Front 2: Non-Modular (--no-amo) Broken Palindrome (d_pal) + Middle-Block Hole (h)
+ Sub-Q CZL (Q in 144..154, d in 35..39) + Unshackled F5 Geometry SAT.

Key mathematical properties:
  1. STRICTLY non-modular standard Schur: only 1 <= x <= y, x + y <= N (including 2x = z).
     Zero modular wraparound constraints.
  2. STRICTLY --no-amo (At-Most-One disabled): only ALO + forbidden triples.
  3. Exact no-AMO broken-palindrome Sinz counter (d_pal):
       dp_x = 0  ==>  for all c: v(x,c) <=> v(M-x,c).
       Since ALO holds and decoding uses a deterministic tie-break symmetric around M/2,
       every unbroken pair receives the identical color and every decoded coloring is
       100% Schur-valid!
  4. Exact no-AMO middle-block hole Sinz counter (h):
       sum_{x in mid} (-v(x, mid_col)) <= h.
       Decoding prioritizes mid_col inside mid_block whenever v(x, mid_col) is true.
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Sequence

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from record_guard import check_and_record_candidate, world_record_found
from sat_common import (
    PROJECT_ROOT,
    count_pal_breaks,
    encode_sinz_atmost,
    find_schur_conflicts,
    solve_clauses,
)


def build_nonmod_noamo_cnf(
    *,
    n: int = 539,
    colors: int = 6,
    pal_mod: int = 541,
    d_pal: int = 20,
    mid_lo: int = 0,
    mid_hi: int = 0,
    mid_col: int = 6,
    mid_holes: int = -1,
    q_val: int | None = None,
    d_val: int | None = None,
    pin_q: bool = True,
    pin_d: bool = False,
    starts: Sequence[int] | None = None,
    pool_masks: dict[int, set[int]] | None = None,
    sym_break_pair: bool = True,
) -> dict[str, Any]:
    """Construct pure non-modular no-AMO CNF with optional d_pal, mid_holes, CZL, starts, pool."""
    use_folding = (pal_mod > 0 and d_pal == 0)
    decoupled: set[int] = set()
    if pal_mod > 0 and pal_mod % 3 == 0:
        m3 = pal_mod // 3
        if 1 <= m3 <= n:
            decoupled.add(m3)
        if 1 <= 2 * m3 <= n:
            decoupled.add(2 * m3)

    pos_to_rep = [-1] * (n + 1)
    rep_members: list[list[int]] = []
    if use_folding:
        for x in range(1, n + 1):
            p = pal_mod - x
            if 1 <= p < x and x not in decoupled and p not in decoupled:
                pos_to_rep[x] = pos_to_rep[p]
                rep_members[pos_to_rep[x]].append(x)
            else:
                pos_to_rep[x] = len(rep_members)
                rep_members.append([x])
    else:
        for x in range(1, n + 1):
            pos_to_rep[x] = len(rep_members)
            rep_members.append([x])

    num_pos_vars = len(rep_members)
    next_var = num_pos_vars * colors + 1

    def alloc_var() -> int:
        nonlocal next_var
        v = next_var
        next_var += 1
        return v

    def var(x: int, c: int) -> int:
        return pos_to_rep[x] * colors + c

    allowed: dict[int, set[int]] = {x: set(range(1, colors + 1)) for x in range(1, n + 1)}

    def forbid(x: int, c: int) -> None:
        if 1 <= x <= n:
            allowed[x].discard(c)

    def force(x: int, c: int) -> None:
        if 1 <= x <= n:
            allowed[x].intersection_update({c})

    def f_fold(x: int) -> int:
        if pal_mod > 0 and 1 <= pal_mod - x <= n:
            return min(x, pal_mod - x)
        m_eff = pal_mod if pal_mod > 0 else n + 1
        return min(x, m_eff - x) if m_eff - x >= 1 else x

    # Optional CZL sub-Q frame (without AMO, non-modular, --no-pin-d default)
    if q_val is not None:
        for x in range(1, n + 1):
            fx = f_fold(x)
            for j in range(1, min(5, colors)):
                if fx < j:
                    forbid(x, j)
            if d_val is not None and d_val > 0 and colors >= 5:
                if fx < d_val or (q_val - d_val < fx < q_val):
                    forbid(x, 5)
                if pin_d and fx == d_val:
                    force(x, 5)
            if colors >= 5:
                if fx < q_val:
                    forbid(x, colors)
                if pin_q and fx == q_val:
                    force(x, colors)

    # Optional explicit class starts (e.g., F5: 1,2,3,4,7,16)
    if starts is not None:
        for col_idx, s_pos in enumerate(starts, start=1):
            if 1 <= s_pos <= n:
                force(s_pos, col_idx)
                for x in range(1, s_pos):
                    forbid(x, col_idx)
                    if pal_mod > 0 and d_pal == 0:
                        mirror = pal_mod - x
                        if 1 <= mirror <= n:
                            forbid(mirror, col_idx)

    # Optional pool masks
    if pool_masks is not None:
        for x, al in pool_masks.items():
            if 1 <= x <= n:
                allowed[x].intersection_update(al)

    # Light WLOG symmetry breaking c(1)=1, c(2)=2 when compatible
    if sym_break_pair and starts is None and pool_masks is None:
        if 1 in allowed[1]:
            force(1, 1)
        if 2 in allowed[2]:
            force(2, 2)

    # Middle-block handling: exact lock if mid_holes == 0, Sinz counter if mid_holes > 0
    extra_clauses: list[list[int]] = []
    if mid_lo > 0 and mid_hi >= mid_lo:
        m_lo, m_hi = max(1, mid_lo), min(n, mid_hi)
        if mid_holes == 0:
            for x in range(m_lo, m_hi + 1):
                force(x, mid_col)
        elif mid_holes > 0:
            # Count holes over distinct representatives in mid block
            seen_r: set[int] = set()
            hole_lits: list[int] = []
            for x in range(m_lo, m_hi + 1):
                r = pos_to_rep[x]
                if r not in seen_r:
                    seen_r.add(r)
                    hole_lits.append(-(r * colors + mid_col))
            extra_clauses.extend(encode_sinz_atmost(hole_lits, mid_holes, alloc_var))

    # Merge allowed domains per representative
    rep_allowed: dict[int, set[int]] = {r: set(range(1, colors + 1)) for r in range(num_pos_vars)}
    for x in range(1, n + 1):
        rep_allowed[pos_to_rep[x]].intersection_update(allowed[x])
    empty_reps = [r for r, al in rep_allowed.items() if not al]
    if empty_reps:
        return {"trivial_unsat": True, "reason": f"empty_domain_reps:{empty_reps[:5]}"}

    clauses_set: set[tuple[int, ...]] = set()
    # 1. ALO ONLY (NO AMO!) + domain unit clauses
    for r in range(num_pos_vars):
        al = sorted(rep_allowed[r])
        clauses_set.add(tuple(r * colors + c for c in al))
        for c in range(1, colors + 1):
            if c not in rep_allowed[r]:
                clauses_set.add((-(r * colors + c),))

    # 2. Pure non-modular standard Schur triples (1 <= x <= y, x + y <= n)
    for x in range(1, n // 2 + 1):
        rx = pos_to_rep[x]
        for y in range(x, n - x + 1):
            ry = pos_to_rep[y]
            rz = pos_to_rep[x + y]
            uniq = sorted({rx, ry, rz})
            for c in range(1, colors + 1):
                if all(c in rep_allowed[r] for r in uniq):
                    clauses_set.add(tuple(-(r * colors + c) for r in uniq))

    # 3. No-AMO broken palindrome Sinz counter (d_pal > 0)
    if pal_mod > 0 and d_pal > 0:
        diff_lits: list[int] = []
        for x in range(1, n + 1):
            y = pal_mod - x
            if x < y <= n and x not in decoupled and y not in decoupled:
                dp = alloc_var()
                diff_lits.append(dp)
                for c in range(1, colors + 1):
                    vx = var(x, c)
                    vy = var(y, c)
                    # dp == 0 ==> v(x,c) <=> v(y,c) (works WITHOUT AMO!)
                    extra_clauses.append([-vx, vy, dp])
                    extra_clauses.append([vx, -vy, dp])
        extra_clauses.extend(encode_sinz_atmost(diff_lits, d_pal, alloc_var))

    all_clauses = [list(cl) for cl in sorted(clauses_set)] + extra_clauses
    return {
        "trivial_unsat": False,
        "n": n,
        "colors": colors,
        "pal_mod": pal_mod,
        "d_pal": d_pal,
        "mid_lo": mid_lo,
        "mid_hi": mid_hi,
        "mid_col": mid_col,
        "mid_holes": mid_holes,
        "q_val": q_val,
        "d_val": d_val,
        "pos_to_rep": pos_to_rep,
        "num_vars": next_var - 1,
        "num_clauses": len(all_clauses),
        "clauses": all_clauses,
    }


def decode_noamo(true_vars: set[int], meta: dict[str, Any]) -> list[int]:
    """Decode no-AMO model deterministically (symmetric tie-break + mid_col priority in mid block)."""
    n = meta["n"]
    k = meta["colors"]
    pos_to_rep = meta["pos_to_rep"]
    m_lo, m_hi, m_col = meta["mid_lo"], meta["mid_hi"], meta["mid_col"]
    coloring = []
    for x in range(1, n + 1):
        base = pos_to_rep[x] * k
        chosen = None
        if m_lo > 0 and m_lo <= x <= m_hi and (base + m_col) in true_vars:
            chosen = m_col
        if chosen is None:
            for c in range(1, k + 1):
                if (base + c) in true_vars:
                    chosen = c
                    break
        if chosen is None:
            raise RuntimeError(f"Unassigned x={x}")
        coloring.append(chosen)
    return coloring


def run_single_task(spec: dict[str, Any]) -> dict[str, Any]:
    """Build and solve one Front 2 non-modular no-AMO task."""
    t0 = time.monotonic()
    tag = spec["tag"]
    meta = build_nonmod_noamo_cnf(
        n=spec.get("n", 539),
        colors=6,
        pal_mod=spec.get("pal_mod", 541),
        d_pal=spec.get("d_pal", 0),
        mid_lo=spec.get("mid_lo", 0),
        mid_hi=spec.get("mid_hi", 0),
        mid_col=spec.get("mid_col", 6),
        mid_holes=spec.get("mid_holes", -1),
        q_val=spec.get("q_val"),
        d_val=spec.get("d_val"),
        pin_q=spec.get("pin_q", True),
        pin_d=spec.get("pin_d", False),
        starts=spec.get("starts"),
        pool_masks=spec.get("pool_masks"),
        sym_break_pair=spec.get("sym_break_pair", True),
    )
    if meta.get("trivial_unsat"):
        return {"tag": tag, "status": "UNSAT", "reason": meta.get("reason"), "wall_sec": 0.0}

    solver = spec.get("solver", "kissat_sat")
    timeout = float(spec.get("timeout", 300.0))
    seed = int(spec.get("seed", 1))
    print(
        f"[Front2] START {tag} N={meta['n']} M={meta['pal_mod']} d_pal={meta['d_pal']} "
        f"mid=[{meta['mid_lo']},{meta['mid_hi']}] h={meta['mid_holes']} Q={meta['q_val']} "
        f"d={meta['d_val']} vars={meta['num_vars']} clauses={meta['num_clauses']} {solver} t={timeout}s",
        flush=True,
    )
    res = solve_clauses(meta["num_vars"], meta["clauses"], solver=solver, timeout_sec=timeout, seed=seed)
    out = {
        "tag": tag,
        "status": res["status"],
        "n": meta["n"],
        "pal_mod": meta["pal_mod"],
        "d_pal": meta["d_pal"],
        "mid_holes": meta["mid_holes"],
        "q_val": meta["q_val"],
        "d_val": meta["d_val"],
        "num_vars": meta["num_vars"],
        "num_clauses": meta["num_clauses"],
        "conflicts": res.get("conflicts"),
        "decisions": res.get("decisions"),
        "solver": solver,
        "wall_sec": round(time.monotonic() - t0, 3),
    }
    if res["status"] == "SAT":
        col = decode_noamo(res["true_vars"], meta)
        rec = check_and_record_candidate(col, k=6, source=f"f2_{tag}", meta=out)
        out["record"] = rec
        print(f"[Front2] SAT HIT!! {tag} rec={rec}", flush=True)
    else:
        print(
            f"[Front2] DONE {tag}: {res['status']} conf={res.get('conflicts')} wall={out['wall_sec']}s",
            flush=True,
        )
    return out


def load_f5_pool(n: int = 539) -> dict[int, set[int]] | None:
    p = PROJECT_ROOT / "seeds" / "gen_539" / "f5_pool_539.json"
    if not p.exists():
        p = PROJECT_ROOT / "seeds" / "f5_pool_539.json"
    if not p.exists():
        return None
    data = json.loads(p.read_text(encoding="utf-8"))
    raw = data.get("allowed") or data.get("pools") or data.get("positions") or data
    pools: dict[int, set[int]] = {}
    if isinstance(raw, list):
        for x in range(1, min(n, len(raw)) + 1):
            pools[x] = {int(c) for c in raw[x - 1] if 1 <= int(c) <= 6}
    elif isinstance(raw, dict):
        for x in range(1, n + 1):
            v = raw.get(str(x))
            if isinstance(v, list):
                pools[x] = {int(c) for c in v if 1 <= int(c) <= 6}
    return pools if pools else None


def build_front2_schedule(worker_id: int, total_workers: int = 4, timeout: float = 360.0, groups: str = "ABC") -> list[dict[str, Any]]:
    """Generate diverse non-modular no-AMO task schedule partitioned across Front 2 workers."""
    tasks: list[dict[str, Any]] = []
    f5_pool = load_f5_pool(539)

    # Group A: Broken Palindrome (d_pal in 14..36) + Middle-Block Hole (h in 2..10) on M=541 & M=542
    if "A" in groups:
      for M, m_lo, m_hi in [(541, 245, 296), (542, 246, 296), (541, 250, 291), (542, 251, 291)]:
        for d_pal, h in [(16, 4), (20, 6), (24, 8), (28, 6), (32, 10), (14, 2), (22, 4), (36, 8)]:
            tasks.append({
                "tag": f"dpal{d_pal}_h{h}_M{M}_{m_lo}_{m_hi}",
                "n": 539,
                "pal_mod": M,
                "d_pal": d_pal,
                "mid_lo": m_lo,
                "mid_hi": m_hi,
                "mid_holes": h,
                "solver": "kissat_sat" if (d_pal + h) % 2 == 0 else "cadical_sat",
                "timeout": timeout,
                "seed": 2000 + M + d_pal * 10 + h,
            })

    # Group B: Sub-Q CZL (Q in 144..154, d in 35..39, --no-amo --no-pin-d, non-modular; Q=151,152 already proved UNSAT!)
    if "B" in groups:
      for Q, d in [(145, 36), (148, 36), (149, 37), (146, 36), (144, 35), (150, 37), (153, 38), (154, 39)]:
        for M in (541, 542):
            m_lo = M - 2 * Q + 1
            m_hi = min(539, 2 * Q - 1)
            # First exact pal (d_pal=0) with h=0 and h=4, then relaxed d_pal=14..20 with h=4
            tasks.append({
                "tag": f"czl_Q{Q}_d{d}_M{M}_dp0_h0",
                "n": 539,
                "pal_mod": M,
                "d_pal": 0,
                "mid_lo": m_lo,
                "mid_hi": m_hi,
                "mid_holes": 0,
                "q_val": Q,
                "d_val": d,
                "pin_q": True,
                "pin_d": False,
                "solver": "cadical_sat" if M == 541 else "kissat_sat",
                "timeout": timeout,
                "seed": 3000 + Q * 10 + M,
            })
            tasks.append({
                "tag": f"czl_Q{Q}_d{d}_M{M}_dp16_h4",
                "n": 539,
                "pal_mod": M,
                "d_pal": 16,
                "mid_lo": m_lo,
                "mid_hi": m_hi,
                "mid_holes": 4,
                "q_val": Q,
                "d_val": d,
                "pin_q": True,
                "pin_d": False,
                "solver": "kissat_sat" if M == 541 else "cadical_sat",
                "timeout": timeout,
                "seed": 3500 + Q * 10 + M,
            })

    # Group C: Unshackled F5 geometry (starts [1,2,3,4,7,16] style, NO rigid middle block, d_pal in 20..36)
    if "C" in groups:
        f5_starts_list = [
            [1, 2, 3, 4, 7, 16],
            [1, 2, 4, 5, 6, 145],
            [1, 2, 3, 4, 15, 40],
            [1, 2, 4, 6, 15, 40],
        ]
        for idx_s, st in enumerate(f5_starts_list):
            for M in (541, 542):
                for d_pal in (20, 26, 32, 36):
                    tasks.append({
                        "tag": f"f5_st{idx_s}_M{M}_dp{d_pal}_nomid",
                        "n": 539,
                        "pal_mod": M,
                        "d_pal": d_pal,
                        "mid_lo": 0,
                        "mid_hi": 0,
                        "mid_holes": -1,
                        "starts": st,
                        "solver": "kissat_sat" if d_pal % 4 == 0 else "cadical_sat",
                        "timeout": timeout,
                        "seed": 4000 + idx_s * 100 + d_pal + M,
                    })
        if f5_pool is not None:
            for M in (541, 542, 540):
                for d_pal in (20, 28, 36):
                    tasks.append({
                        "tag": f"f5pool_M{M}_dp{d_pal}_nomid",
                        "n": 539,
                        "pal_mod": M,
                        "d_pal": d_pal,
                        "mid_lo": 0,
                        "mid_hi": 0,
                        "mid_holes": -1,
                        "pool_masks": f5_pool,
                        "solver": "cadical_sat" if d_pal == 28 else "kissat_sat",
                        "timeout": timeout,
                        "seed": 4800 + d_pal + M,
                    })

    # Interleave so every worker gets a mix of A, B, C
    return [t for i, t in enumerate(tasks) if i % total_workers == worker_id]


def selftest() -> int:
    """Verify no-AMO d_pal and mid_holes on S(5)=160 (fast SAT check) and small N=44."""
    print("[Front2 SELFTEST] Checking N=44 K=4 (no-AMO d_pal=4 mid_holes=2)...")
    meta44 = build_nonmod_noamo_cnf(
        n=44, colors=4, pal_mod=45, d_pal=4, mid_lo=18, mid_hi=27, mid_col=4, mid_holes=2
    )
    res44 = solve_clauses(meta44["num_vars"], meta44["clauses"], solver="cadical_sat", timeout_sec=10.0)
    assert res44["status"] == "SAT", f"Expected SAT for N=44, got {res44}"
    col44 = decode_noamo(res44["true_vars"], meta44)
    confs44 = find_schur_conflicts(col44)
    br44, tot44 = count_pal_breaks(col44, 45)
    holes44 = sum(1 for x in range(18, 28) if col44[x - 1] != 4)
    assert len(confs44) == 0, f"N=44 conflicts={confs44}"
    assert br44 <= 4, f"N=44 pal breaks {br44} > 4"
    assert holes44 <= 2, f"N=44 mid holes {holes44} > 2"
    print(f"  PASS N=44: confs=0 pal_breaks={br44}/{tot44} (<=4) mid_holes={holes44} (<=2)")

    print("[Front2 SELFTEST] Checking N=120 K=5 (no-AMO d_pal=4, mid=[48..73] mid_holes=2)...")
    meta120 = build_nonmod_noamo_cnf(n=120, colors=5, pal_mod=121, d_pal=4, mid_lo=48, mid_hi=73, mid_col=5, mid_holes=2)
    res120 = solve_clauses(meta120["num_vars"], meta120["clauses"], solver="cadical_sat", timeout_sec=15.0)
    assert res120["status"] == "SAT", f"Expected SAT for N=120, got {res120}"
    col120 = decode_noamo(res120["true_vars"], meta120)
    assert len(find_schur_conflicts(col120)) == 0
    br120, tot120 = count_pal_breaks(col120, 121)
    h120 = sum(1 for x in range(48, 74) if col120[x - 1] != 5)
    assert br120 <= 4 and h120 <= 2
    print(f"  PASS N=120: confs=0 pal_breaks={br120}/{tot120} (<=4) mid_holes={h120} (<=2) wall={res120['wall_time_sec']:.3f}s")
    print("[Front2 SELFTEST] Checking N=160 K=5 (no-AMO d_pal=0 exact pal, Q=44 mid=[72..89] mid_holes=6)...")
    meta160 = build_nonmod_noamo_cnf(n=160, colors=5, pal_mod=161, d_pal=0, q_val=44, mid_lo=72, mid_hi=89, mid_col=5, mid_holes=6)
    res160 = solve_clauses(meta160["num_vars"], meta160["clauses"], solver="cadical_sat", timeout_sec=15.0)
    assert res160["status"] == "SAT", f"Expected SAT for S(5)=160, got {res160}"
    col160 = decode_noamo(res160["true_vars"], meta160)
    assert len(find_schur_conflicts(col160)) == 0
    br160, tot160 = count_pal_breaks(col160, 161)
    assert br160 == 0
    print(f"  PASS N=160: confs=0 pal_breaks={br160}/{tot160} wall={res160['wall_time_sec']:.3f}s")
    print("[Front2 SELFTEST] ALL PASSED!")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Front 2: Non-modular no-AMO SAT worker")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--worker-id", type=int, default=0)
    ap.add_argument("--total-workers", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=360.0)
    ap.add_argument("--groups", type=str, default="ABC")
    ap.add_argument("--log-jsonl", type=str, default="")
    args = ap.parse_args()

    if args.selftest:
        return selftest()

    schedule = build_front2_schedule(args.worker_id, args.total_workers, timeout=args.timeout, groups=args.groups)
    log_path = Path(args.log_jsonl) if args.log_jsonl else None
    if log_path:
        log_path.parent.mkdir(parents=True, exist_ok=True)

    for task in schedule:
        if world_record_found():
            print("[Front2] World record flag detected; stopping cleanly.", flush=True)
            break
        res = run_single_task(task)
        if log_path:
            with log_path.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(res) + "\n")
        if res.get("status") == "SAT":
            break
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
