#!/usr/bin/env python3
"""Twisted Multiplicative Symmetry SAT & Palindromic/Freeze2 LNS-SAT for S(6) >= 539.

Implements:
1. Exact Twisted Multiplicative Symmetry SAT:
     c(M - x) = c(x)  [optional, if use_neg=True]
     c(u * x mod M) = pi(c(x))
   Automatically handles singular/self-conflicting orbits (e.g., M/2, M/3, divisors of M)
   by decoupling only singular elements instead of rendering the whole formula trivially UNSAT.
2. Relaxed Twist-Break SAT (controlled K broken twist edges via Sinz sequential counter)
   on top of palindromic folding mod M (decoupling (M/3, 2M/3) when M % 3 == 0).
3. Palindromic-Folded LNS-SAT & Freeze-2-Clean-Colors SAT repair for low-conflict checkpoints.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time
from collections import deque
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from sat_common import (
    CHECKPOINTS_DIR,
    double_verify,
    encode_sinz_atmost,
    find_schur_conflicts,
    load_coloring,
    save_coloring_checkpoint,
    solve_clauses,
)

# Named color permutations on 0..5 (6 colors)
NAMED_PERMS: Dict[str, List[int]] = {
    "id": [0, 1, 2, 3, 4, 5],
    "2x3": [1, 0, 3, 2, 5, 4],       # (01)(23)(45), order 2, 0 fixed
    "2x2": [1, 0, 3, 2, 4, 5],       # (01)(23), order 2, 2 fixed (4,5)
    "2x1": [1, 0, 2, 3, 4, 5],       # (01), order 2, 4 fixed
    "3x2": [1, 2, 0, 4, 5, 3],       # (012)(345), order 3, 0 fixed
    "3x1": [1, 2, 0, 3, 4, 5],       # (012), order 3, 3 fixed
    "4x1_2": [1, 2, 3, 0, 5, 4],     # (0123)(45), order 4, 0 fixed
    "4x1": [1, 2, 3, 0, 4, 5],       # (0123), order 4, 2 fixed
    "5x1": [1, 2, 3, 4, 0, 5],       # (01234), order 5, 1 fixed (color 5)
    "6x1": [1, 2, 3, 4, 5, 0],       # (012345), order 6, 0 fixed
    "3_2": [1, 2, 0, 4, 3, 5],       # (012)(34), order 6, 1 fixed
}


def perm_compose(p: Sequence[int], q: Sequence[int]) -> Tuple[int, ...]:
    """Return p o q: (p o q)(k) = p[q[k]]."""
    return tuple(p[q[k]] for k in range(len(p)))


def perm_inv(p: Sequence[int]) -> Tuple[int, ...]:
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def perm_order(p: Sequence[int]) -> int:
    cur = tuple(range(len(p)))
    for d in range(1, 25):
        cur = perm_compose(p, cur)
        if cur == tuple(range(len(p))):
            return d
    return 0


def mult_order(u: int, M: int) -> Tuple[int, bool]:
    """Return (order_of_u_mod_M, hits_minus_one)."""
    if math.gcd(u, M) != 1:
        return 0, False
    cur = u % M
    hits_neg = False
    for d in range(1, M + 1):
        if cur == M - 1:
            hits_neg = True
        if cur == 1:
            return d, hits_neg
        cur = (cur * u) % M
    return 0, False


def find_interesting_multipliers(M: int, max_order: int = 12) -> List[Tuple[int, int, bool]]:
    """Find representatives of each cyclic subgroup order <= max_order in Z_M^*."""
    seen_subgroups = set()
    results: List[Tuple[int, int, bool]] = []
    for u in range(2, M - 1):
        if math.gcd(u, M) != 1:
            continue
        ord_u, hits_neg = mult_order(u, M)
        if 2 <= ord_u <= max_order:
            # Canonical subgroup key (including -1 if hits_neg)
            gen = set()
            cur = 1
            for _ in range(ord_u):
                gen.add(cur)
                cur = (cur * u) % M
            key = (ord_u, hits_neg, frozenset(gen))
            if key not in seen_subgroups:
                seen_subgroups.add(key)
                results.append((u, ord_u, hits_neg))
    results.sort(key=lambda t: (t[1], not t[2], t[0]))
    return results


def build_twisted_orbits(
    N: int,
    M: int,
    u: int,
    pi: Sequence[int],
    use_neg: bool = True,
    decouple_singular: bool = True,
) -> Tuple[List[int], List[Tuple[int, ...]], List[List[int]], Dict[str, int]]:
    """Compute orbit representative and color permutation for each x in 1..N.

    Returns:
      rep[x] in 0..num_reps-1 for x in 1..N (rep[0] unused)
      x_perm[x]: permutation such that c(x) = x_perm[x][c(rep[x])]
      allowed[r]: list of allowed colors (0..K-1) for representative r
      stats: dict with orbit counts & decoupled singular elements
    """
    K = len(pi)
    id_p = tuple(range(K))
    pi_t = tuple(pi)
    pi_inv = perm_inv(pi_t)

    visited = [False] * M
    # Map element x in 1..M-1 -> (orbit_id, perm_set)
    elem_orbit = [-1] * M
    elem_perms: List[set] = [set() for _ in range(M)]
    orbits: List[List[int]] = []

    for start in range(1, M):
        if visited[start]:
            continue
        oid = len(orbits)
        members: List[int] = []
        q = deque([(start, id_p)])
        visited[start] = True
        elem_orbit[start] = oid
        elem_perms[start].add(id_p)
        while q:
            x, p = q.popleft()
            members.append(x)
            # Neighbors: u*x with pi, u^{-1}*x with pi^{-1}, and optionally M-x with id
            nxt_list = [((u * x) % M, perm_compose(pi_t, p))]
            if use_neg:
                nxt_list.append(((M - x) % M, p))
            for y, np_p in nxt_list:
                if y == 0:
                    continue
                if not visited[y]:
                    visited[y] = True
                    elem_orbit[y] = oid
                    elem_perms[y].add(np_p)
                    q.append((y, np_p))
                else:
                    if np_p not in elem_perms[y]:
                        elem_perms[y].add(np_p)
                        # Re-propagate stabilizing permutations
                        q.append((y, np_p))
        orbits.append(sorted(set(members)))

    # Determine allowed colors per orbit and detect self-conflicting / empty orbits
    rep_of_x = [-1] * (N + 1)
    perm_of_x: List[Tuple[int, ...]] = [id_p] * (N + 1)
    allowed_of_rep: List[List[int]] = []
    n_singular_elems = 0
    n_normal_orbits = 0

    for oid, members in enumerate(orbits):
        in_range = [x for x in members if 1 <= x <= N]
        if not in_range:
            continue
        # Intersection of valid base colors c(r)
        valid_base = []
        for c0 in range(K):
            ok = True
            for x in in_range:
                imgs = {p[c0] for p in elem_perms[x]}
                if len(imgs) > 1:
                    ok = False
                    break
            if ok:
                valid_base.append(c0)

        # Also check self-monochromatic triples strictly inside this orbit on 1..N
        if valid_base:
            in_set = set(in_range)
            # Pick one representative perm per x (all agree on valid_base)
            p_one = {x: next(iter(elem_perms[x])) for x in in_range}
            filtered_base = []
            for c0 in valid_base:
                bad = False
                for x in in_range:
                    cx = p_one[x][c0]
                    for y in in_range:
                        if y < x:
                            continue
                        z = x + y
                        if z > N:
                            break
                        if z in in_set and p_one[y][c0] == cx and p_one[z][c0] == cx:
                            bad = True
                            break
                    if bad:
                        break
                if not bad:
                    filtered_base.append(c0)
            valid_base = filtered_base

        if not valid_base and decouple_singular:
            # Decouple ONLY this singular orbit into free individual variables
            for x in in_range:
                rid = len(allowed_of_rep)
                rep_of_x[x] = rid
                perm_of_x[x] = id_p
                allowed_of_rep.append(list(range(K)))
                n_singular_elems += 1
        else:
            rid = len(allowed_of_rep)
            allowed_of_rep.append(valid_base)
            n_normal_orbits += 1
            for x in in_range:
                rep_of_x[x] = rid
                perm_of_x[x] = next(iter(elem_perms[x]))

    stats = {
        "num_reps": len(allowed_of_rep),
        "num_normal_orbits": n_normal_orbits,
        "num_decoupled_elems": n_singular_elems,
        "empty_reps": sum(1 for a in allowed_of_rep if len(a) == 0),
    }
    return rep_of_x, perm_of_x, allowed_of_rep, stats


def solve_twisted_exact(
    N: int,
    M: int,
    u: int,
    pi_name: str,
    use_neg: bool = True,
    sumfree_mod: bool = False,
    solver: str = "kissat",
    timeout: float = 10.0,
    seed: int = 1,
    decouple_singular: bool = True,
    sym_branch: int = 0,
) -> Dict:
    """Solve exact twisted multiplicative symmetry SAT (no AMO for speed).

    sym_branch selects varied symmetry-breaking pins on c(1), c(2), c(3) so parallel
    portfolio runs explore distinct branches cleanly.
    """
    pi = NAMED_PERMS[pi_name]
    K = len(pi)
    t0 = time.monotonic()
    rep_of_x, perm_of_x, allowed_of_rep, stats = build_twisted_orbits(
        N, M, u, pi, use_neg=use_neg, decouple_singular=decouple_singular
    )
    if stats["empty_reps"] > 0:
        return {
            "status": "UNSAT",
            "reason": "empty_orbit_domain",
            "N": N,
            "M": M,
            "u": u,
            "pi": pi_name,
            "use_neg": use_neg,
            **stats,
            "wall_sec": time.monotonic() - t0,
        }

    num_reps = stats["num_reps"]
    inv_perms = [perm_inv(p) for p in perm_of_x]

    def var_rep(r: int, c: int) -> int:
        return r * K + c + 1

    def var_x(x: int, c: int) -> int:
        return var_rep(rep_of_x[x], inv_perms[x][c])

    clauses: List[List[int]] = []
    # ALO + forbidden colors for each rep
    for r in range(num_reps):
        al = allowed_of_rep[r]
        clauses.append([var_rep(r, c) for c in al])
        al_set = set(al)
        for c in range(K):
            if c not in al_set:
                clauses.append([-var_rep(r, c)])

    # Symmetry breaking (branch-configurable without losing satisfiability when sym_branch==0):
    # Pick c(1) from allowed colors of rep(1); if sym_branch > 0, vary chosen orbit/color pin.
    r1 = rep_of_x[1]
    al1 = allowed_of_rep[r1]
    if al1:
        c1_pin = al1[sym_branch % len(al1)]
        clauses.append([var_x(1, c1_pin)])
        # Optional secondary branch hint on c(2) != c(1) (always valid since 1+1=2!)
        # If sym_branch >= 10, pin c(2) to a specific non-c1 allowed color for branch splitting
        if sym_branch >= 10 and rep_of_x[2] != r1:
            al2 = [c for c in range(K) if inv_perms[2][c] in allowed_of_rep[rep_of_x[2]] and c != c1_pin]
            if al2:
                c2_pin = al2[(sym_branch - 10) % len(al2)]
                clauses.append([var_x(2, c2_pin)])

    # Deduplicated forbidden triples
    seen = set()
    for x in range(1, N + 1):
        for y in range(x, N + 1):
            z = x + y
            if z <= N:
                pass
            elif sumfree_mod and z > M and z - M <= N:
                z = z - M
            else:
                if not sumfree_mod:
                    break
                continue
            for c in range(K):
                vx = var_x(x, c)
                vy = var_x(y, c)
                vz = var_x(z, c)
                # Simplify repeated literals (e.g. x==y or same rep/color)
                lits = sorted({-vx, -vy, -vz})
                key = tuple(lits)
                if key not in seen:
                    seen.add(key)
                    clauses.append(lits)

    num_vars = num_reps * K
    res = solve_clauses(
        num_vars=num_vars,
        clauses=clauses,
        solver=solver,
        timeout_sec=timeout,
        seed=seed,
    )
    out = {
        "status": res["status"],
        "N": N,
        "M": M,
        "u": u,
        "pi": pi_name,
        "use_neg": use_neg,
        "sumfree_mod": sumfree_mod,
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "decisions": res.get("decisions"),
        "conflicts": res.get("conflicts"),
        "propagations": res.get("propagations"),
        "solver_sec": res.get("wall_time_sec"),
        "wall_sec": round(time.monotonic() - t0, 4),
        **stats,
    }
    if res["status"] == "SAT":
        model_pos = res["true_vars"]
        coloring = []
        for x in range(1, N + 1):
            chosen = None
            for c in range(K):
                if var_x(x, c) in model_pos:
                    chosen = c + 1
                    break
            assert chosen is not None
            coloring.append(chosen)
        confs = find_schur_conflicts(coloring)
        n_conf = len(confs)
        out["verified_conflicts"] = n_conf
        if n_conf == 0:
            tag = f"sat_twist_n{N}_M{M}_u{u}_{pi_name}_neg{int(use_neg)}"
            saved = save_coloring_checkpoint(
                CHECKPOINTS_DIR / tag,
                coloring,
                K,
                conflicts=0,
                meta={"source": f"sat_twist exact M={M} u={u} pi={pi_name} neg={use_neg}", **out},
                verify_if_zero=True,
            )
            out["saved_txt"] = saved["txt_path"]
            out["saved_json"] = saved["json_path"]
            out["double_verified"] = saved.get("verified_ok", False)
    return out


def solve_twisted_relaxed(
    N: int,
    M: int,
    u: int,
    pi_name: str,
    max_breaks: int = 8,
    pal_fold: bool = True,
    solver: str = "kissat",
    timeout: float = 40.0,
    seed: int = 1,
    sym_branch: int = 0,
) -> Dict:
    """Palindromic-folded SAT with at most `max_breaks` violations of c(u*x) = pi(c(x))."""
    pi = NAMED_PERMS[pi_name]
    K = len(pi)
    t0 = time.monotonic()

    # Build palindromic representative mapping on 1..N (auto-breaking (M/3, 2M/3) if M%3==0)
    rep_of_x = [-1] * (N + 1)
    reps: List[List[int]] = []
    if pal_fold:
        m3 = M // 3 if (M % 3 == 0) else -1
        for x in range(1, N + 1):
            if rep_of_x[x] != -1:
                continue
            y = M - x
            if y == x or y < 1 or y > N or x == m3 or y == m3:
                rid = len(reps)
                rep_of_x[x] = rid
                reps.append([x])
            else:
                rid = len(reps)
                rep_of_x[x] = rid
                rep_of_x[y] = rid
                reps.append([x, y])
    else:
        for x in range(1, N + 1):
            rep_of_x[x] = x - 1
            reps.append([x])

    num_reps = len(reps)

    def var_r(r: int, c: int) -> int:
        return r * K + c + 1

    clauses: List[List[int]] = []
    # ALO + AMO (needed for exact equivalence c(y)==pi(c(x)))
    for r in range(num_reps):
        clauses.append([var_r(r, c) for c in range(K)])
        for c1 in range(K):
            for c2 in range(c1 + 1, K):
                clauses.append([-var_r(r, c1), -var_r(r, c2)])

    # Symmetry breaking: pin c(1) (and optionally c(2) != c(1) for branch splitting)
    c1_pin = sym_branch % K
    clauses.append([var_r(rep_of_x[1], c1_pin)])
    if sym_branch >= 10 and rep_of_x[2] != rep_of_x[1]:
        c2_pin = (c1_pin + 1 + ((sym_branch - 10) % (K - 1))) % K
        clauses.append([var_r(rep_of_x[2], c2_pin)])

    # Forbidden Schur triples (1 <= x <= y, x + y <= N)
    seen = set()
    for x in range(1, N + 1):
        rx = rep_of_x[x]
        for y in range(x, N - x + 1):
            ry = rep_of_x[y]
            rz = rep_of_x[x + y]
            for c in range(K):
                lits = sorted({-var_r(rx, c), -var_r(ry, c), -var_r(rz, c)})
                key = tuple(lits)
                if key not in seen:
                    seen.add(key)
                    clauses.append(lits)

    # Collect unique twist edges (rx -> ry) on folded reps
    next_var = num_reps * K + 1
    diff_vars: List[int] = []
    seen_edges = set()
    for x in range(1, N + 1):
        y = (u * x) % M
        if y < 1 or y > N:
            continue
        rx = rep_of_x[x]
        ry = rep_of_x[y]
        if rx == ry:
            continue
        if (rx, ry) in seen_edges:
            continue
        seen_edges.add((rx, ry))
        dv = next_var
        next_var += 1
        diff_vars.append(dv)
        # If dv == 0, then for every c: var(rx, c) -> var(ry, pi[c])
        for c in range(K):
            clauses.append([-var_r(rx, c), var_r(ry, pi[c]), dv])

    # Sinz sequential counter: sum(diff_vars) <= max_breaks
    next_var_box = [next_var]

    def alloc_var() -> int:
        v = next_var_box[0]
        next_var_box[0] += 1
        return v

    sinz_clauses = encode_sinz_atmost(diff_vars, max_breaks, alloc_var)
    clauses.extend(sinz_clauses)
    num_vars = next_var_box[0] - 1

    res = solve_clauses(
        num_vars=num_vars,
        clauses=clauses,
        solver=solver,
        timeout_sec=timeout,
        seed=seed,
    )
    out = {
        "status": res["status"],
        "mode": "twisted_relaxed",
        "N": N,
        "M": M,
        "u": u,
        "pi": pi_name,
        "pal_fold": pal_fold,
        "max_breaks": max_breaks,
        "num_reps": num_reps,
        "num_twist_edges": len(diff_vars),
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "decisions": res.get("decisions"),
        "conflicts": res.get("conflicts"),
        "propagations": res.get("propagations"),
        "solver_sec": res.get("wall_time_sec"),
        "wall_sec": round(time.monotonic() - t0, 4),
    }
    if res["status"] == "SAT":
        model_pos = res["true_vars"]
        coloring = []
        for x in range(1, N + 1):
            r = rep_of_x[x]
            chosen = next(c + 1 for c in range(K) if var_r(r, c) in model_pos)
            coloring.append(chosen)
        n_conf = len(find_schur_conflicts(coloring))
        out["verified_conflicts"] = n_conf
        if n_conf == 0:
            tag = f"sat_twistrel_n{N}_M{M}_u{u}_{pi_name}_k{max_breaks}"
            saved = save_coloring_checkpoint(
                CHECKPOINTS_DIR / tag,
                coloring,
                K,
                conflicts=0,
                meta={"source": f"sat_twist_relaxed M={M} u={u} pi={pi_name} k={max_breaks}", **out},
                verify_if_zero=True,
            )
            out["saved_txt"] = saved["txt_path"]
            out["saved_json"] = saved["json_path"]
            out["double_verified"] = saved.get("verified_ok", False)
    return out


def detect_dominant_pal_mod(col: Sequence[int]) -> Tuple[int, float]:
    """Detect dominant palindromic modulus M in {N, N+1, N+2, N+3} and its agreement rate."""
    N = len(col)
    best_m, best_rate = 0, -1.0
    for M in (N, N + 1, N + 2, N + 3):
        m3 = M // 3 if M % 3 == 0 else -1
        agree = 0
        total = 0
        for x in range(1, N + 1):
            y = M - x
            if x < y <= N and x != m3 and y != m3:
                total += 1
                if col[x - 1] == col[y - 1]:
                    agree += 1
        rate = agree / total if total else 0.0
        if rate > best_rate:
            best_rate = rate
            best_m = M
    return best_m, best_rate


def solve_freeze2_or_pal_lns(
    coloring_path: Path,
    mode: str = "freeze2",
    freeze_colors: Optional[Tuple[int, ...]] = None,
    pal_mod: int = -1,
    freeze_frac: float = 0.35,
    target_free: int = 300,
    solver: str = "kissat",
    timeout: float = 30.0,
    seed: int = 1,
) -> Dict:
    """High-freedom matched-modulus LNS-SAT:
    - pal_mod == -1: auto-detect dominant modulus M (use M iff agreement >= 0.85, else 0 unfolded!)
    - pal_mod == 0: strictly unfolded (no palindromic coupling)
    - pal_mod > 0: explicit palindromic folding mod pal_mod
    Modes:
    - 'freeze1': lock ONLY the single cleanest largest color class, free ALL remaining ~400 elements.
    - 'freeze2': lock ONLY 2 cleanest color classes (exact subset), free ALL other elements.
    - 'pal_lns': keep `freeze_frac` of intact symmetric non-conflicting pairs fixed, free ALL rest.
    - 'sum2hop': free ALL conflicting elements + their 1-hop and 2-hop Schur sum-graph neighbors
      (x, y, x+y, z-x) up to `target_free`, plus matched mirrors if pal_mod > 0!
    """
    t0 = time.monotonic()
    col, meta = load_coloring(coloring_path)
    N = len(col)
    K = 6
    rng = np.random.default_rng(seed)

    dom_m, dom_rate = detect_dominant_pal_mod(col)
    if pal_mod == -1:
        pal_mod = dom_m if dom_rate >= 0.85 else 0

    # Identify all elements participating in any conflict
    bad_elems = set()
    col_conflicts = [0] * (K + 1)
    for x in range(1, N + 1):
        cx = col[x - 1]
        for y in range(x, N - x + 1):
            if col[y - 1] == cx and col[x + y - 1] == cx:
                bad_elems.add(x)
                bad_elems.add(y)
                bad_elems.add(x + y)
                col_conflicts[cx] += 1

    fixed: Dict[int, int] = {}
    if mode in ("freeze1", "freeze2", "freeze3"):
        from itertools import combinations
        n_freeze = int(mode[-1])
        if freeze_colors is None:
            order = sorted(
                range(1, K + 1),
                key=lambda c: (col_conflicts[c], -sum(1 for v in col if v == c)),
            )
            clean = [c for c in order if col_conflicts[c] == 0]
            if len(clean) >= n_freeze:
                combos = list(combinations(clean, n_freeze))
                # Sort combinations by largest total frozen elements first, then rotate by seed
                combos.sort(key=lambda tup: -sum(1 for v in col if v in tup))
                freeze_colors = combos[(max(0, int(seed) - 1)) % len(combos)]
            else:
                freeze_colors = tuple(order[:n_freeze])
        fc_set = set(freeze_colors)
        for x in range(1, N + 1):
            if col[x - 1] in fc_set and x not in bad_elems:
                fixed[x] = col[x - 1] - 1  # 0-indexed
        # Ensure frozen subset is strictly conflict-free
        for x in list(fixed.keys()):
            for y in list(fixed.keys()):
                if y < x:
                    continue
                z = x + y
                if z in fixed and fixed[x] == fixed[y] == fixed[z]:
                    fixed.pop(z, None)
    elif mode == "freeze2p":
        # Phase-transition sweet spot between freeze3 (0.4s UNSAT) and freeze2 (200s TIMEOUT):
        # Lock 2 cleanest colors fully + `freeze_frac` of a 3rd clean color (preferring elements
        # NOT 1-hop adjacent to conflicting elements!).
        from itertools import combinations
        order = sorted(
            range(1, K + 1),
            key=lambda c: (col_conflicts[c], -sum(1 for v in col if v == c)),
        )
        clean = [c for c in order if col_conflicts[c] == 0]
        if len(clean) >= 3:
            combos = list(combinations(clean, 3))
            combos.sort(key=lambda tup: -sum(1 for v in col if v in tup))
            c_a, c_b, c_c = combos[(max(0, int(seed) - 1)) % len(combos)]
        else:
            c_a, c_b, c_c = order[0], order[1], order[2]
        freeze_colors = (c_a, c_b, c_c)
        # 1-hop neighbors of bad_elems
        near_bad = set(bad_elems)
        for b in bad_elems:
            for u in range(1, N - b + 1):
                if col[u - 1] == c_c or col[b + u - 1] == c_c:
                    near_bad.add(u)
                    near_bad.add(b + u)
            for u in range(1, b // 2 + 1):
                if col[u - 1] == c_c or col[b - u - 1] == c_c:
                    near_bad.add(u)
                    near_bad.add(b - u)
        for x in range(1, N + 1):
            if col[x - 1] in (c_a, c_b) and x not in bad_elems:
                fixed[x] = col[x - 1] - 1
        c3_far = [x for x in range(1, N + 1) if col[x - 1] == c_c and x not in near_bad]
        c3_near = [x for x in range(1, N + 1) if col[x - 1] == c_c and x in near_bad and x not in bad_elems]
        c3_pool = list(c3_far) + list(c3_near)
        n_keep3 = int(round(len(c3_pool) * freeze_frac))
        for x in c3_pool[:n_keep3]:
            fixed[x] = c_c - 1
        for x in list(fixed.keys()):
            for y in list(fixed.keys()):
                if y < x:
                    continue
                z = x + y
                if z in fixed and fixed[x] == fixed[y] == fixed[z]:
                    fixed.pop(z, None)
    elif mode == "sum2hop":
        # Full 1-hop & prioritized 2-hop Schur sum-graph neighborhood release!
        free_set = set(bad_elems)
        # 1-hop: any u forming a sum triple with an element b in bad_elems
        hop1_scores: Dict[int, int] = {}
        for b in list(bad_elems):
            cb = col[b - 1]
            # b + u = w  => u in 1..N-b
            for u in range(1, N - b + 1):
                w = b + u
                weight = 3 if (col[u - 1] == cb or col[w - 1] == cb or col[u - 1] == col[w - 1]) else 1
                hop1_scores[u] = hop1_scores.get(u, 0) + weight
                hop1_scores[w] = hop1_scores.get(w, 0) + weight
            # u + v = b
            for u in range(1, b // 2 + 1):
                v = b - u
                weight = 3 if (col[u - 1] == cb or col[v - 1] == cb or col[u - 1] == col[v - 1]) else 1
                hop1_scores[u] = hop1_scores.get(u, 0) + weight
                hop1_scores[v] = hop1_scores.get(v, 0) + weight
        # Sort 1-hop by score + tiny jitter for seed diversity
        hop1_ranked = sorted(
            [u for u in hop1_scores if u not in free_set],
            key=lambda u: -(hop1_scores[u] + float(rng.uniform(0, 1.5))),
        )
        # Take strong 1-hop core (~half target_free), then expand 2-hop from top 1-hop
        hop1_take = hop1_ranked[: max(60, target_free // 2)]
        free_set.update(hop1_take)
        if pal_mod > 0:
            for u in list(free_set):
                m = pal_mod - u
                if 1 <= m <= N:
                    free_set.add(m)
        # 2-hop expansion from top 40 1-hop nodes
        hop2_scores: Dict[int, int] = {}
        for b in hop1_take[:40]:
            cb = col[b - 1]
            for u in range(1, N - b + 1):
                w = b + u
                if col[u - 1] == cb or col[w - 1] == cb:
                    hop2_scores[u] = hop2_scores.get(u, 0) + 2
                    hop2_scores[w] = hop2_scores.get(w, 0) + 2
            for u in range(1, b // 2 + 1):
                v = b - u
                if col[u - 1] == cb or col[v - 1] == cb:
                    hop2_scores[u] = hop2_scores.get(u, 0) + 2
                    hop2_scores[v] = hop2_scores.get(v, 0) + 2
        hop2_ranked = sorted(
            [u for u in range(1, N + 1) if u not in free_set],
            key=lambda u: -(hop2_scores.get(u, 0) + float(rng.uniform(0, 2.0))),
        )
        for u in hop2_ranked:
            if len(free_set) >= target_free:
                break
            free_set.add(u)
            if pal_mod > 0:
                m = pal_mod - u
                if 1 <= m <= N:
                    free_set.add(m)
        for x in range(1, N + 1):
            if x not in free_set:
                fixed[x] = col[x - 1] - 1
    elif mode == "pal_lns":
        M = pal_mod if pal_mod > 0 else dom_m
        pal_mod = M
        m3 = M // 3 if M % 3 == 0 else -1
        # Collect intact palindromic pairs not touching bad_elems
        clean_pairs = []
        seen_p = set()
        for x in range(1, N + 1):
            if x in seen_p or x in bad_elems or x == m3:
                continue
            y = M - x
            if 1 <= y <= N and y != x and y not in bad_elems and y != m3 and col[x - 1] == col[y - 1]:
                clean_pairs.append((x, y))
                seen_p.add(x)
                seen_p.add(y)
        n_keep = max(1, int(len(clean_pairs) * freeze_frac))
        if clean_pairs:
            idx = rng.choice(len(clean_pairs), size=min(n_keep, len(clean_pairs)), replace=False)
            for i in idx:
                x, y = clean_pairs[int(i)]
                fixed[x] = col[x - 1] - 1
                fixed[y] = col[y - 1] - 1
    else:
        raise ValueError(f"Unknown mode: {mode}")

    # Assign SAT rep IDs for all FREE elements (with optional palindromic folding)
    free_rep: Dict[int, int] = {}
    num_reps = 0
    m3 = pal_mod // 3 if (pal_mod > 0 and pal_mod % 3 == 0) else -1
    for x in range(1, N + 1):
        if x in fixed or x in free_rep:
            continue
        if pal_mod > 0:
            y = pal_mod - x
            if 1 <= y <= N and y != x and y not in fixed and y not in free_rep and x != m3 and y != m3:
                free_rep[x] = num_reps
                free_rep[y] = num_reps
                num_reps += 1
                continue
        free_rep[x] = num_reps
        num_reps += 1

    # Domain pruning from 2-fixed-1-free triples BEFORE emitting CNF
    allowed = [[True] * K for _ in range(num_reps)]
    binary_clauses = set()
    ternary_clauses = set()

    for x in range(1, N + 1):
        fx = fixed.get(x)
        rx = free_rep.get(x)
        for y in range(x, N - x + 1):
            z = x + y
            fy = fixed.get(y)
            fz = fixed.get(z)
            n_fixed = (fx is not None) + (fy is not None) + (fz is not None)
            if n_fixed == 3:
                if fx == fy == fz:
                    return {"status": "UNSAT", "reason": "fixed_conflict", "wall_sec": time.monotonic() - t0}
                continue
            elif n_fixed == 2:
                if fx is None:
                    if fy == fz:
                        allowed[rx][fy] = False
                elif fy is None:
                    if fx == fz:
                        allowed[free_rep[y]][fx] = False
                else:
                    if fx == fy:
                        allowed[free_rep[z]][fx] = False
            elif n_fixed == 1:
                if fx is not None:
                    c = fx
                    ry, rz = free_rep[y], free_rep[z]
                    if ry == rz:
                        allowed[ry][c] = False
                    else:
                        a, b = (ry, rz) if ry < rz else (rz, ry)
                        binary_clauses.add((a, b, c))
                elif fy is not None:
                    c = fy
                    rz = free_rep[z]
                    if rx == rz:
                        allowed[rx][c] = False
                    else:
                        a, b = (rx, rz) if rx < rz else (rz, rx)
                        binary_clauses.add((a, b, c))
                else:
                    c = fz
                    ry = free_rep[y]
                    if rx == ry:
                        allowed[rx][c] = False
                    else:
                        a, b = (rx, ry) if rx < ry else (ry, rx)
                        binary_clauses.add((a, b, c))
            else:
                ry, rz = free_rep[y], free_rep[z]
                trip = tuple(sorted({rx, ry, rz}))
                ternary_clauses.add(trip)

    # Check empty domains
    for r in range(num_reps):
        if not any(allowed[r]):
            return {
                "status": "UNSAT",
                "reason": "domain_wipeout",
                "mode": mode,
                "fixed_count": len(fixed),
                "free_count": N - len(fixed),
                "num_reps": num_reps,
                "wall_sec": round(time.monotonic() - t0, 4),
            }

    def var_r(r: int, c: int) -> int:
        return r * K + c + 1

    clauses: List[List[int]] = []
    for r in range(num_reps):
        al = [var_r(r, c) for c in range(K) if allowed[r][c]]
        clauses.append(al)
        for c in range(K):
            if not allowed[r][c]:
                clauses.append([-var_r(r, c)])

    for a, b, c in binary_clauses:
        if allowed[a][c] and allowed[b][c]:
            clauses.append([-var_r(a, c), -var_r(b, c)])

    for trip in ternary_clauses:
        if len(trip) == 1:
            # Self-triple on single folded rep -> impossible for any color!
            return {
                "status": "UNSAT",
                "reason": "folded_self_triple",
                "mode": mode,
                "wall_sec": round(time.monotonic() - t0, 4),
            }
        elif len(trip) == 2:
            a, b = trip
            for c in range(K):
                if allowed[a][c] and allowed[b][c]:
                    clauses.append([-var_r(a, c), -var_r(b, c)])
        else:
            a, b, d = trip
            for c in range(K):
                if allowed[a][c] and allowed[b][c] and allowed[d][c]:
                    clauses.append([-var_r(a, c), -var_r(b, c), -var_r(d, c)])

    res = solve_clauses(
        num_vars=num_reps * K,
        clauses=clauses,
        solver=solver,
        timeout_sec=timeout,
        seed=seed,
    )
    out = {
        "status": res["status"],
        "mode": mode,
        "input": str(coloring_path.name),
        "N": N,
        "pal_mod": pal_mod,
        "freeze_colors": list(freeze_colors) if freeze_colors else None,
        "fixed_count": len(fixed),
        "free_count": N - len(fixed),
        "num_reps": num_reps,
        "num_vars": num_reps * K,
        "num_clauses": len(clauses),
        "decisions": res.get("decisions"),
        "conflicts": res.get("conflicts"),
        "propagations": res.get("propagations"),
        "solver_sec": res.get("wall_time_sec"),
        "wall_sec": round(time.monotonic() - t0, 4),
    }
    if res["status"] == "SAT":
        model_pos = res["true_vars"]
        new_col = []
        for x in range(1, N + 1):
            if x in fixed:
                new_col.append(fixed[x] + 1)
            else:
                r = free_rep[x]
                chosen = next(c + 1 for c in range(K) if var_r(r, c) in model_pos)
                new_col.append(chosen)
        n_conf = len(find_schur_conflicts(new_col))
        out["verified_conflicts"] = n_conf
        if n_conf == 0:
            tag = f"sat_{mode}_n{N}_{coloring_path.stem}_s{seed}"
            saved = save_coloring_checkpoint(
                CHECKPOINTS_DIR / tag,
                new_col,
                K,
                conflicts=0,
                meta={"source": f"sat_twist {mode} from {coloring_path.name}", **out},
                verify_if_zero=True,
            )
            out["saved_txt"] = saved["txt_path"]
            out["saved_json"] = saved["json_path"]
            out["double_verified"] = saved.get("verified_ok", False)
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_ex = sub.add_parser("exact")
    p_ex.add_argument("--n", type=int, required=True)
    p_ex.add_argument("--M", type=int, required=True)
    p_ex.add_argument("--u", type=int, required=True)
    p_ex.add_argument("--pi", choices=list(NAMED_PERMS.keys()), required=True)
    p_ex.add_argument("--no-neg", action="store_true")
    p_ex.add_argument("--sumfree-mod", action="store_true")
    p_ex.add_argument("--solver", default="kissat")
    p_ex.add_argument("--timeout", type=float, default=10.0)
    p_ex.add_argument("--seed", type=int, default=1)

    p_rel = sub.add_parser("relaxed")
    p_rel.add_argument("--n", type=int, required=True)
    p_rel.add_argument("--M", type=int, required=True)
    p_rel.add_argument("--u", type=int, required=True)
    p_rel.add_argument("--pi", choices=list(NAMED_PERMS.keys()), required=True)
    p_rel.add_argument("--max-breaks", type=int, default=8)
    p_rel.add_argument("--no-pal", action="store_true")
    p_rel.add_argument("--solver", default="kissat")
    p_rel.add_argument("--timeout", type=float, default=30.0)
    p_rel.add_argument("--seed", type=int, default=1)

    p_lns = sub.add_parser("lns")
    p_lns.add_argument("input", type=Path)
    p_lns.add_argument("--mode", choices=["freeze1", "freeze2", "freeze2p", "freeze3", "pal_lns", "sum2hop"], default="freeze2")
    p_lns.add_argument("--pal-mod", type=int, default=-1)
    p_lns.add_argument("--freeze-frac", type=float, default=0.35)
    p_lns.add_argument("--target-free", type=int, default=300)
    p_lns.add_argument("--solver", default="kissat")
    p_lns.add_argument("--timeout", type=float, default=30.0)
    p_lns.add_argument("--seed", type=int, default=1)

    args = ap.parse_args()
    if args.cmd == "exact":
        res = solve_twisted_exact(
            args.n, args.M, args.u, args.pi,
            use_neg=not args.no_neg, sumfree_mod=args.sumfree_mod,
            solver=args.solver, timeout=args.timeout, seed=args.seed,
        )
    elif args.cmd == "relaxed":
        res = solve_twisted_relaxed(
            args.n, args.M, args.u, args.pi,
            max_breaks=args.max_breaks, pal_fold=not args.no_pal,
            solver=args.solver, timeout=args.timeout, seed=args.seed,
        )
    else:
        res = solve_freeze2_or_pal_lns(
            args.input, mode=args.mode, pal_mod=args.pal_mod,
            freeze_frac=args.freeze_frac, target_free=args.target_free,
            solver=args.solver, timeout=args.timeout, seed=args.seed,
        )
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
