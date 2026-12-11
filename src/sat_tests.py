#!/usr/bin/env python3
"""Unit tests for sat_common, sat_frame, and lns_repair."""

from __future__ import annotations

import itertools
import json
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from lns_repair import TripleIndex, build_and_solve_lns_window, select_free_window  # noqa: E402
from sat_common import (  # noqa: E402
    PROJECT_ROOT,
    count_pal_breaks,
    double_verify,
    encode_sinz_atleast,
    encode_sinz_atmost,
    find_schur_conflicts,
    load_coloring,
)
from sat_frame import build_schur_cnf, load_color_pool, parse_mod_hint  # noqa: E402


def _eval_cnf(clauses: list[list[int]], assignment: dict[int, bool]) -> bool:
    for cl in clauses:
        sat = False
        for lit in cl:
            v = abs(lit)
            val = assignment[v]
            if (lit > 0 and val) or (lit < 0 and not val):
                sat = True
                break
        if not sat:
            return False
    return True


def _satisfies_cnf_partial(clauses: list[list[int]], true_lits: set[int]) -> list[list[int]]:
    bad: list[list[int]] = []
    for cl in clauses:
        if not any((lit > 0 and lit in true_lits) or (lit < 0 and (-lit) not in true_lits) for lit in cl):
            bad.append(cl)
    return bad


class SatLnsUnitTests(unittest.TestCase):
    def test_sinz_atmost_and_atleast_exhaustive(self) -> None:
        from pysat.solvers import Solver

        n = 6
        lits = list(range(1, n + 1))
        for k in range(0, n + 2):
            next_v = n + 1

            def alloc() -> int:
                nonlocal next_v
                v = next_v
                next_v += 1
                return v

            clauses = encode_sinz_atmost(lits, k, alloc)
            with Solver(name="cadical195", bootstrap_with=clauses) as solver:
                for bits in itertools.product((False, True), repeat=n):
                    hw = sum(1 for b in bits if b)
                    assump = [(i + 1) if bits[i] else -(i + 1) for i in range(n)]
                    self.assertEqual(solver.solve(assumptions=assump), hw <= k, f"atmost failed n={n} k={k} bits={bits}")

        for k_min in range(0, n + 2):
            next_v = n + 1

            def alloc_min() -> int:
                nonlocal next_v
                v = next_v
                next_v += 1
                return v

            clauses = encode_sinz_atleast(lits, k_min, alloc_min)
            with Solver(name="cadical195", bootstrap_with=clauses) as solver:
                for bits in itertools.product((False, True), repeat=n):
                    hw = sum(1 for b in bits if b)
                    assump = [(i + 1) if bits[i] else -(i + 1) for i in range(n)]
                    self.assertEqual(solver.solve(assumptions=assump), hw >= k_min, f"atleast failed n={n} k_min={k_min} bits={bits}")

    def test_czl_537_seed_satisfies_sat_frame_cnf(self) -> None:
        col, _ = load_coloring(PROJECT_ROOT / "seeds" / "s6_537.txt", max_colors=6)
        cnf = build_schur_cnf(
            n=537,
            colors=6,
            pal_mod=538,
            max_asym=0,
            sumfree_mod=True,
            frame_mode="czl",
            q_val=151,
            d_val=38,
        )
        true_lits = {cnf["pos_to_rep"][x] * 6 + col[x - 1] for x in range(1, 538)}
        bad = _satisfies_cnf_partial(cnf["clauses"], true_lits)
        self.assertEqual(bad, [], f"s6_537 violated CZL CNF: {bad[:5]}")

    def test_mck538_satisfies_asym_14_cnf(self) -> None:
        col, _ = load_coloring(PROJECT_ROOT / "seeds" / "s6_538.txt", max_colors=6)
        breaks, total = count_pal_breaks(col, 539)
        self.assertEqual(breaks, 14)
        self.assertEqual(total, 269)

        cnf = build_schur_cnf(
            n=538,
            colors=6,
            pal_mod=539,
            max_asym=14,
            sumfree_mod=False,
            frame_mode="starts",
            starts=[1, 2, 6, 4, 5, 145],
        )
        # Note: s6_538 raw starts are {1:1, 2:2, 3:6, 4:4, 5:5, 6:145}.
        true_lits = {cnf["pos_to_rep"][x] * 6 + col[x - 1] for x in range(1, 539)}
        for x, y, dp in cnf["asym_pairs"]:
            if col[x - 1] != col[y - 1]:
                true_lits.add(dp)
        # Solve with only the Sinz auxiliary vars unconstrained: test with kissat on constrained assumptions?
        # Here just check non-Sinz clauses (all triples, ALO, AMO, diff defs, starts):
        non_sinz = [cl for cl in cnf["clauses"] if all(abs(l) <= 538 * 6 + 269 for l in cl)]
        bad = _satisfies_cnf_partial(non_sinz, true_lits)
        self.assertEqual(bad, [], f"s6_538 violated asym=14 CNF: {bad[:5]}")

    def test_doubling_2x_and_triple_index_matches_verify(self) -> None:
        # Construct N=5, K=2 with single 2x=z violation (2,2,4, color=1)
        col = [2, 1, 2, 1, 2]
        confs = find_schur_conflicts(col)
        self.assertEqual(confs, [(2, 2, 4, 1)])
        ti = TripleIndex(5)
        self.assertEqual(ti.find_conflicts(np.asarray([0] + col, dtype=np.int32)), [(2, 2, 4, 1)])

        # Verify against real checkpoints
        for rel, exp_n, exp_k, exp_c in [
            ("checkpoints/ls_n160_k5_c1_t0_0001.txt", 160, 5, 1),
            ("checkpoints/ls_n539_k6_c2_t2_0026.txt", 539, 6, 2),
            ("checkpoints/ls_n539_k6_c2_t4_0025.json", 539, 6, 2),
        ]:
            c_list, _ = load_coloring(PROJECT_ROOT / rel, max_colors=exp_k, expected_n=exp_n)
            c_arr = np.asarray([0] + c_list, dtype=np.int32)
            c1 = find_schur_conflicts(c_list)
            c2 = TripleIndex(exp_n).find_conflicts(c_arr)
            self.assertEqual(len(c1), exp_c)
            self.assertEqual(c1, c2)

    def test_m3_break_pair_540(self) -> None:
        cnf_strict = build_schur_cnf(n=539, colors=6, pal_mod=540, max_asym=0, auto_break_m3=False)
        # Strict exact folding mod 540 forces c(180)==c(360), violating 180+180=360 -> 6 unit negatives
        self.assertIsNone(cnf_strict["auto_broken_m3"])
        self.assertEqual(cnf_strict["pos_to_rep"][180], cnf_strict["pos_to_rep"][360])

        cnf_auto = build_schur_cnf(n=539, colors=6, pal_mod=540, max_asym=0, auto_break_m3=True)
        self.assertEqual(cnf_auto["auto_broken_m3"], [180, 360])
        self.assertNotEqual(cnf_auto["pos_to_rep"][180], cnf_auto["pos_to_rep"][360])

    def test_mod_hint_and_pool_json(self) -> None:
        h = parse_mod_hint("11:1,3,8,10:1:0.75")
        self.assertEqual(h["m"], 11)
        self.assertEqual(h["residues"], {1, 3, 8, 10})
        self.assertEqual(h["color"], 1)
        self.assertAlmostEqual(h["frac"], 0.75)

        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "pool.json"
            p.write_text(json.dumps({"allowed": [[1], [1, 2], [2, 3], [1, 2, 3]]}), encoding="utf-8")
            masks = load_color_pool(p, n=4, k=3)
            self.assertEqual(masks[1], {1})
            self.assertEqual(masks[2], {1, 2})
            self.assertEqual(masks[3], {2, 3})


if __name__ == "__main__":
    unittest.main(verbosity=2)
