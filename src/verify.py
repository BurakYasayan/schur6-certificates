#!/usr/bin/env python3
"""Standalone, zero-dependency Schur coloring verifier (stdlib only).

Mathematical definition (Standard Schur Coloring of {1..N} with colors {1..K}):
  Valid iff for all 1 <= x <= y with x + y <= N (EXPLICITLY including x == y,
  i.e., 2*x == z), NOT (c(x) == c(y) == c(x + y)).
  Every color c(i) must be an integer in {1..K}, with N >= 1.

Exit codes:
  0: Valid coloring with 0 Schur conflicts.
  1: One or more Schur conflicts found.
  2: Malformed input, length mismatch, color out of range, or invalid CLI usage.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path


def _is_strict_int(val: object) -> bool:
    """Return True iff val is an int and NOT a bool."""
    return isinstance(val, int) and not isinstance(val, bool)


def _coloring_from_classes(classes: object, expected_n: int | None) -> list[int]:
    """Convert a JSON 'classes' representation into 0-based coloring list."""
    if not isinstance(classes, list) or len(classes) == 0:
        raise ValueError("JSON 'classes' must be a non-empty list")

    elements: dict[int, int] = {}
    max_elem = 0
    for color_idx, cls in enumerate(classes, start=1):
        if not isinstance(cls, list):
            raise ValueError(f"JSON 'classes[{color_idx - 1}]' must be a list")
        for item in cls:
            if not _is_strict_int(item) or item < 1:
                raise ValueError(
                    f"JSON 'classes[{color_idx - 1}]' contains invalid element {item!r}"
                )
            if item in elements:
                raise ValueError(
                    f"Element {item} appears in multiple color classes "
                    f"({elements[item]} and {color_idx})"
                )
            elements[item] = color_idx
            if item > max_elem:
                max_elem = item

    n = expected_n if expected_n is not None else max_elem
    if n < 1:
        raise ValueError("N must be >= 1")
    if max_elem > n:
        raise ValueError(f"Element {max_elem} in 'classes' exceeds N={n}")

    coloring: list[int] = []
    for k in range(1, n + 1):
        if k not in elements:
            raise ValueError(f"Element {k} missing from 'classes' for N={n}")
        coloring.append(elements[k])
    return coloring


def parse_json_coloring(raw: str, max_colors: int) -> tuple[list[int], str]:
    """Parse canonical JSON coloring or classes format."""
    try:
        data = json.loads(raw)
    except json.JSONDecodeError as exc:
        raise ValueError(f"Malformed JSON: {exc}") from exc

    if not isinstance(data, dict):
        raise ValueError("JSON root must be an object")

    json_n: int | None = None
    if "N" in data:
        if not _is_strict_int(data["N"]) or data["N"] < 1:
            raise ValueError(f"Invalid JSON 'N': {data['N']!r}")
        json_n = data["N"]

    json_colors: int | None = None
    if "colors" in data:
        if not _is_strict_int(data["colors"]) or data["colors"] < 1:
            raise ValueError(f"Invalid JSON 'colors': {data['colors']!r}")
        json_colors = data["colors"]
        if json_colors > max_colors:
            raise ValueError(
                f"JSON 'colors'={json_colors} exceeds --max-colors={max_colors}"
            )

    coloring_from_arr: list[int] | None = None
    if "coloring" in data:
        arr = data["coloring"]
        if not isinstance(arr, list):
            raise ValueError("JSON 'coloring' must be a list")
        for idx, val in enumerate(arr):
            if not _is_strict_int(val):
                raise ValueError(
                    f"Non-integer value {val!r} at coloring[{idx}]"
                )
        coloring_from_arr = arr

    coloring_from_cls: list[int] | None = None
    if "classes" in data:
        coloring_from_cls = _coloring_from_classes(data["classes"], json_n)

    if coloring_from_arr is None and coloring_from_cls is None:
        raise ValueError("JSON must contain 'coloring' or 'classes'")

    if coloring_from_arr is not None and coloring_from_cls is not None:
        if coloring_from_arr != coloring_from_cls:
            raise ValueError("JSON 'coloring' and 'classes' disagree")

    coloring = coloring_from_arr if coloring_from_arr is not None else coloring_from_cls
    assert coloring is not None

    if len(coloring) < 1:
        raise ValueError("Coloring cannot be empty (N >= 1 required)")
    if json_n is not None and len(coloring) != json_n:
        raise ValueError(
            f"Length mismatch: JSON 'N'={json_n} but coloring has length {len(coloring)}"
        )

    effective_max = min(max_colors, json_colors) if json_colors is not None else max_colors
    if "classes" in data and isinstance(data["classes"], list) and len(data["classes"]) > effective_max:
        raise ValueError(
            f"JSON 'classes' has {len(data['classes'])} classes, exceeding max {effective_max}"
        )
    for pos, col in enumerate(coloring, start=1):
        if col < 1 or col > effective_max:
            raise ValueError(
                f"Color out of range at position {pos}: {col} not in {{1..{effective_max}}}"
            )

    return coloring, "json"


def parse_text_coloring(raw: str, max_colors: int) -> tuple[list[int], str]:
    """Parse space/newline/comma-separated ints OR contiguous digit string."""
    stripped = raw.strip()
    if not stripped:
        raise ValueError("Input file is empty")

    tokens = [tok for tok in re.split(r"[\s,]+", stripped) if tok]
    if not tokens:
        raise ValueError("Input file contains no tokens")

    if len(tokens) == 1 and len(tokens[0]) > 1 and tokens[0].isdigit() and tokens[0].isascii() and max_colors <= 9:
        coloring = [int(ch) for ch in tokens[0]]
        fmt = "txt-digits"
    else:
        coloring = []
        for idx, tok in enumerate(tokens, start=1):
            if not re.fullmatch(r"[+-]?\d+", tok):
                raise ValueError(f"Non-integer token #{idx}: {tok!r}")
            coloring.append(int(tok))
        fmt = "txt-ints"

    if len(coloring) < 1:
        raise ValueError("Coloring cannot be empty (N >= 1 required)")

    for pos, col in enumerate(coloring, start=1):
        if col < 1 or col > max_colors:
            raise ValueError(
                f"Color out of range at position {pos}: {col} not in {{1..{max_colors}}}"
            )

    return coloring, fmt


def load_coloring(path: Path, max_colors: int) -> tuple[list[int], str]:
    """Read and auto-detect format (.json vs .txt) for a coloring file."""
    try:
        raw = path.read_text(encoding="utf-8")
    except OSError as exc:
        raise ValueError(f"Cannot read {path}: {exc}") from exc
    except UnicodeDecodeError as exc:
        raise ValueError(f"File is not valid UTF-8 text: {exc}") from exc

    stripped = raw.lstrip()
    if path.suffix.lower() == ".json" or stripped.startswith("{"):
        return parse_json_coloring(raw, max_colors)
    return parse_text_coloring(raw, max_colors)


def verify_schur(coloring: list[int], count_all: bool = False) -> tuple[int, tuple[int, int, int, int] | None]:
    """Check 1 <= x <= y, x + y <= N (including x == y) for monochromatic x+y=z.

    Returns (conflict_count, first_triple_or_none) where first_triple is (x, y, z, color).
    """
    n = len(coloring)
    # 1-indexed array to keep all Schur indices exact and off-by-one-free.
    c = [0] + coloring
    conflicts = 0
    first: tuple[int, int, int, int] | None = None

    for x in range(1, n // 2 + 1):
        cx = c[x]
        for y in range(x, n - x + 1):
            if c[y] == cx and c[x + y] == cx:
                conflicts += 1
                if first is None:
                    first = (x, y, x + y, cx)
                    if not count_all:
                        return conflicts, first

    return conflicts, first


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify standard Schur k-coloring of {1..N} (including 2x = z)."
    )
    parser.add_argument("path", type=Path, help="Path to .txt or .json coloring file")
    parser.add_argument(
        "--max-colors",
        type=int,
        default=6,
        help="Maximum allowed color value K (colors must lie in 1..K; default: 6)",
    )
    parser.add_argument(
        "--expected-n",
        type=int,
        default=None,
        help="Require exact coloring length N",
    )
    parser.add_argument(
        "--count-all",
        action="store_true",
        help="Count and report total conflicting triples instead of stopping at first",
    )

    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:
        return 2 if exc.code != 0 else 0

    if args.max_colors < 1:
        print(f"ERROR: --max-colors must be >= 1 (got {args.max_colors})", file=sys.stderr)
        return 2
    if args.expected_n is not None and args.expected_n < 1:
        print(f"ERROR: --expected-n must be >= 1 (got {args.expected_n})", file=sys.stderr)
        return 2

    try:
        coloring, fmt = load_coloring(args.path, args.max_colors)
        n = len(coloring)
        if args.expected_n is not None and n != args.expected_n:
            raise ValueError(
                f"Length mismatch: expected N={args.expected_n}, got N={n}"
            )
    except ValueError as exc:
        print(f"INVALID_INPUT: {exc}", file=sys.stderr)
        return 2

    conflicts, first = verify_schur(coloring, count_all=args.count_all)
    used_colors = sorted(set(coloring))

    if conflicts == 0:
        print(
            f"VALID: N={n} max_colors={args.max_colors} used_colors={len(used_colors)} "
            f"format={fmt} conflicts=0"
        )
        return 0

    assert first is not None
    x, y, z, col = first
    if args.count_all:
        print(
            f"CONFLICT: N={n} max_colors={args.max_colors} format={fmt} "
            f"first=({x}, {y}, {z}, color={col}) total_conflicts={conflicts}"
        )
    else:
        print(
            f"CONFLICT: N={n} max_colors={args.max_colors} format={fmt} "
            f"first=({x}, {y}, {z}, color={col}) conflicts>=1"
        )
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
