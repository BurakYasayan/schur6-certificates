#!/usr/bin/env python3
"""Comprehensive positive and negative test suite for verify.py and src/verify."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SRC_DIR = Path(__file__).resolve().parent
VERIFY_PY = SRC_DIR / "verify.py"
VERIFY_C = SRC_DIR / "verify"

S4_44 = [
    1, 2, 1, 3, 1, 4, 2, 4, 1, 2, 1, 3, 4, 3, 2, 2, 4, 4, 1, 3, 2, 3,
    3, 2, 3, 1, 4, 4, 2, 3, 3, 1, 3, 1, 2, 1, 4, 3, 4, 1, 3, 1, 2, 1,
]


def run_both(path: Path, extra_args: list[str] | None = None) -> tuple[subprocess.CompletedProcess[str], subprocess.CompletedProcess[str]]:
    args = [str(path), *(extra_args or [])]
    res_py = subprocess.run(
        [sys.executable, str(VERIFY_PY), *args],
        capture_output=True,
        text=True,
        timeout=15,
    )
    res_c = subprocess.run(
        [str(VERIFY_C), *args],
        capture_output=True,
        text=True,
        timeout=15,
    )
    return res_py, res_c


def coloring_to_classes(coloring: list[int], k: int) -> list[list[int]]:
    classes: list[list[int]] = [[] for _ in range(k)]
    for idx, c in enumerate(coloring, start=1):
        classes[c - 1].append(idx)
    return classes


class VerifierTestSuite(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.assertTrue(VERIFY_PY.exists(), f"Missing {VERIFY_PY}")
        self.assertTrue(VERIFY_C.exists(), f"Missing compiled binary {VERIFY_C}")

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def write_txt(self, name: str, content: str) -> Path:
        p = self.root / name
        p.write_text(content, encoding="utf-8")
        return p

    def write_json(self, name: str, obj: object) -> Path:
        p = self.root / name
        p.write_text(json.dumps(obj), encoding="utf-8")
        return p

    def assert_both_valid(self, path: Path, extra_args: list[str] | None = None) -> None:
        res_py, res_c = run_both(path, extra_args)
        self.assertEqual(res_py.returncode, 0, f"verify.py failed on {path}: {res_py.stdout} {res_py.stderr}")
        self.assertEqual(res_c.returncode, 0, f"src/verify failed on {path}: {res_c.stdout} {res_c.stderr}")
        self.assertIn("VALID:", res_py.stdout)
        self.assertIn("VALID:", res_c.stdout)

    def assert_both_conflict(
        self,
        path: Path,
        expected_triple: str,
        expected_total: int | None = None,
        extra_args: list[str] | None = None,
    ) -> None:
        args = list(extra_args or [])
        if expected_total is not None and "--count-all" not in args:
            args.append("--count-all")
        res_py, res_c = run_both(path, args)
        self.assertEqual(res_py.returncode, 1, f"verify.py expected rc=1 on {path}: {res_py.stdout} {res_py.stderr}")
        self.assertEqual(res_c.returncode, 1, f"src/verify expected rc=1 on {path}: {res_c.stdout} {res_c.stderr}")
        self.assertIn(expected_triple, res_py.stdout)
        self.assertIn(expected_triple, res_c.stdout)
        if expected_total is not None:
            self.assertIn(f"total_conflicts={expected_total}", res_py.stdout)
            self.assertIn(f"total_conflicts={expected_total}", res_c.stdout)

    def assert_both_invalid_input(self, path: Path, extra_args: list[str] | None = None) -> None:
        res_py, res_c = run_both(path, extra_args)
        self.assertEqual(res_py.returncode, 2, f"verify.py expected rc=2 on {path}: {res_py.stdout} {res_py.stderr}")
        self.assertEqual(res_c.returncode, 2, f"src/verify expected rc=2 on {path}: {res_c.stdout} {res_c.stderr}")

    def test_positive_small_schur_witnesses(self) -> None:
        cases = [
            ("n1", [1], 1),
            ("n4", [1, 2, 2, 1], 2),
            ("n13", [1, 2, 2, 1, 3, 3, 3, 3, 3, 1, 2, 2, 1], 3),
            ("n44", S4_44, 4),
        ]
        for label, col, k in cases:
            n = len(col)
            txt_space = self.write_txt(f"{label}_space.txt", " ".join(map(str, col)) + "\n")
            txt_digits = self.write_txt(f"{label}_digits.txt", "".join(map(str, col)) + "\n")
            txt_comma = self.write_txt(f"{label}_comma.txt", ", ".join(map(str, col)))
            js_col = self.write_json(
                f"{label}_col.json",
                {
                    "notes": 'decoy "coloring": [9, 9, 9]',
                    "N": n,
                    "colors": k,
                    "coloring": col,
                },
            )
            js_cls = self.write_json(
                f"{label}_cls.json",
                {"N": n, "colors": k, "classes": coloring_to_classes(col, k)},
            )
            for p in (txt_space, txt_digits, txt_comma, js_col, js_cls):
                self.assert_both_valid(p, ["--max-colors", str(k), "--expected-n", str(n)])
                self.assert_both_valid(p)

    def test_negative_single_x_lt_y_conflict(self) -> None:
        # [2, 1, 1, 3, 1]: ONLY conflict is (2, 3, 5, color=1), strictly x < y.
        col = [2, 1, 1, 3, 1]
        p_txt = self.write_txt("conflict_x_lt_y.txt", " ".join(map(str, col)))
        p_json = self.write_json("conflict_x_lt_y.json", {"N": 5, "colors": 3, "coloring": col})
        for p in (p_txt, p_json):
            self.assert_both_conflict(p, "first=(2, 3, 5, color=1)", expected_total=None)
            self.assert_both_conflict(p, "first=(2, 3, 5, color=1)", expected_total=1, extra_args=["--max-colors", "3"])

    def test_negative_single_2x_eq_z_conflict(self) -> None:
        # [1, 2, 3, 2]: ONLY conflict is (2, 2, 4, color=2), strictly 2x == z.
        col = [1, 2, 3, 2]
        p_txt = self.write_txt("conflict_2x.txt", "1232")
        p_json = self.write_json("conflict_2x.json", {"N": 4, "colors": 3, "coloring": col})
        for p in (p_txt, p_json):
            self.assert_both_conflict(p, "first=(2, 2, 4, color=2)", expected_total=None)
            self.assert_both_conflict(p, "first=(2, 2, 4, color=2)", expected_total=1, extra_args=["--max-colors", "3"])

    def test_negative_count_all_multiple_conflicts(self) -> None:
        # [1, 1, 1, 1]: conflicts (1,1,2), (1,2,3), (1,3,4), (2,2,4) => 4 total.
        p = self.write_txt("all_ones.txt", "1 1 1 1")
        self.assert_both_conflict(p, "first=(1, 1, 2, color=1)", expected_total=4)

    def test_negative_out_of_range_and_malformed(self) -> None:
        bad_cases: list[tuple[Path, list[str] | None]] = [
            (self.write_txt("zero.txt", "1 0 2 1"), None),
            (self.write_txt("zero_digits.txt", "1021"), None),
            (self.write_txt("seven.txt", "1 2 7 1"), None),
            (self.write_txt("neg.txt", "1 -1 2 1"), None),
            (self.write_txt("empty.txt", "   \n\t  "), None),
            (self.write_txt("alpha.txt", "1 2 abc 1"), None),
            (self.write_txt("len_mismatch.txt", "1 2 2 1"), ["--expected-n", "5"]),
            (self.write_txt("max_colors_small.txt", "1 2 2 1 3"), ["--max-colors", "2"]),
            (self.write_json("json_zero.json", {"N": 2, "colors": 2, "coloring": [1, 0]}), None),
            (self.write_json("json_seven.json", {"N": 2, "colors": 6, "coloring": [1, 7]}), None),
            (self.write_json("json_bool.json", {"N": 2, "colors": 2, "coloring": [1, True]}), None),
            (self.write_json("json_float.json", {"N": 2, "colors": 2, "coloring": [1, 2.0]}), None),
            (self.write_json("json_n_mismatch.json", {"N": 5, "colors": 2, "coloring": [1, 2, 2, 1]}), None),
            (self.write_json("json_colors_exceed.json", {"N": 4, "colors": 5, "coloring": [1, 2, 2, 1]}), ["--max-colors", "4"]),
            (self.write_json("json_classes_dup.json", {"N": 3, "colors": 2, "classes": [[1, 2], [2, 3]]}), None),
            (self.write_json("json_classes_gap.json", {"N": 4, "colors": 2, "classes": [[1, 4], [2]]}), None),
            (self.write_txt("bad_json.json", '{"coloring": [1, 2, }'), None),
            (self.write_txt("trailing_json.json", '{"coloring": [1]} extra'), None),
        ]
        for path, args in bad_cases:
            self.assert_both_invalid_input(path, args)

        missing = self.root / "does_not_exist.txt"
        self.assert_both_invalid_input(missing)


if __name__ == "__main__":
    unittest.main(verbosity=2)
