#!/usr/bin/env python3
"""Structural SAT encoder and solver for standard and palindromic Schur colorings.

Supports:
- Standard Schur CNF: 1 <= x <= y, x + y <= N (including 2x = z), with ALO + optional AMO.
- Optional cyclic sum-free mod M (--sumfree-mod).
- Exact palindromic mod-M folding (--pal-mod M, default N+1; 0 disables).
- Controlled asymmetry relaxation (--max-asym K_asym) via Sinz sequential counter.
- Chen-Zhu-Long frame g(Q, d), middle-block locking, and class-start constraints.
- Symmetry breaking (pair, canonical first-appearance, explicit starts).
- Modular residue hints (--mod-hint m:residues:color[:frac]) with full lock or Sinz lower bound.
- Candidate color pool / mask support (--pool-json).
- Kissat / CaDiCaL / PySAT solving with telemetry and automatic double-verification.
"""

from __future__ import annotations

import argparse
import json
import random
import sys
import time
from pathlib import Path
from typing import Any

# Ensure sibling imports work when invoked as `python src/sat_frame.py` or imported as `src.sat_frame`.
_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from sat_common import (  # noqa: E402
    CHECKPOINTS_DIR,
    count_pal_breaks,
    encode_sinz_atleast,
    encode_sinz_atmost,
    find_schur_conflicts,
    save_coloring_checkpoint,
    solve_clauses,
)


def parse_mod_hint(spec: str, default_frac: float = 1.0) -> dict[str, Any]:
    """Parse 'm:res1,res2,...:color[:frac]' modular residue hint specification."""
    parts = spec.strip().split(":")
    if len(parts) not in (3, 4):
        raise ValueError(
            f"Invalid --mod-hint {spec!r}; expected m:r1,r2,...:color[:frac]"
        )
    m = int(parts[0])
    if m < 2:
        raise ValueError(f"--mod-hint modulus must be >= 2 (got {m})")
    residues = sorted({int(r.strip()) % m for r in parts[1].split(",") if r.strip()})
    if not residues:
        raise ValueError(f"--mod-hint {spec!r} has no residues")
    color = int(parts[2])
    frac = float(parts[3]) if len(parts) == 4 else float(default_frac)
    if not (0.0 < frac <= 1.0):
        raise ValueError(f"--mod-hint frac must be in (0, 1] (got {frac})")
    return {"m": m, "residues": set(residues), "color": color, "frac": frac, "raw": spec}


def load_color_pool(path: Path | str, n: int, k: int, min_weight: float = 0.0) -> dict[int, set[int]]:
    """Load per-position allowed color masks from JSON pool file.

    Supports multiple JSON layouts:
    - {'pools': [...]} / {'allowed': [...]} / {'allowed_colors': [...]} / {'positions': ...} / {'domain': ...}
    - list of length N (0-indexed for 1..N), each item a list of allowed colors or {color: weight}
    - dict keyed by '1'..'N' -> list of allowed colors or {color: weight}
    - dict {'weights': ...} with per-position {color: weight}
    """
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    raw_map: Any = None
    if isinstance(data, list):
        raw_map = data
    elif isinstance(data, dict):
        for key in ("pools", "allowed", "allowed_colors", "positions", "domain", "weights", "mask"):
            if key in data:
                raw_map = data[key]
                break
        if raw_map is None and "1" in data:
            raw_map = data
    if raw_map is None:
        raise ValueError(f"Unsupported pool JSON schema in {path}")

    def extract_allowed(entry: Any, pos: int) -> set[int]:
        if isinstance(entry, list):
            if entry and isinstance(entry[0], (int, float)) and len(entry) == k and any(
                isinstance(v, float) or v == 0 for v in entry
            ):
                # Dense weight vector of length K for colors 1..K.
                allowed = {c for c, w in enumerate(entry, start=1) if float(w) > min_weight}
                if not allowed:
                    best_c = max(range(1, k + 1), key=lambda c: float(entry[c - 1]))
                    allowed = {best_c}
                return allowed
            cols = {int(c) for c in entry if 1 <= int(c) <= k}
            return cols
        if isinstance(entry, dict):
            # Might be {'allowed': [...]} or {'1': weight, ...}
            if "allowed" in entry and isinstance(entry["allowed"], list):
                return {int(c) for c in entry["allowed"] if 1 <= int(c) <= k}
            if "colors" in entry and isinstance(entry["colors"], list):
                return {int(c) for c in entry["colors"] if 1 <= int(c) <= k}
            if "weights" in entry and isinstance(entry["weights"], dict):
                entry = entry["weights"]
            weights = {int(ck): float(cv) for ck, cv in entry.items() if str(ck).lstrip("-").isdigit()}
            if not weights:
                raise ValueError(f"Empty/invalid weight dict at pos {pos} in {path}")
            allowed = {
                c
                for c, w in weights.items()
                if 1 <= c <= k and (w > min_weight if min_weight == 0.0 else w >= min_weight)
            }
            if not allowed:
                best_c = max((c for c in weights if 1 <= c <= k), key=lambda c: weights[c])
                allowed = {best_c}
            return allowed
        raise ValueError(f"Invalid pool entry at pos {pos}: {entry!r}")

    pools: dict[int, set[int]] = {}
    if isinstance(raw_map, list):
        if len(raw_map) < n:
            raise ValueError(f"Pool list length {len(raw_map)} < N={n}")
        for x in range(1, n + 1):
            pools[x] = extract_allowed(raw_map[x - 1], x)
    elif isinstance(raw_map, dict):
        for x in range(1, n + 1):
            if str(x) in raw_map:
                pools[x] = extract_allowed(raw_map[str(x)], x)
            elif x in raw_map:
                pools[x] = extract_allowed(raw_map[x], x)
    else:
        raise ValueError(f"Invalid pool container in {path}")
    return pools


def _resolve_mid_range(
    n: int,
    m: int,
    frame_mode: str,
    q_val: int | None,
    mid_start: int | None,
    mid_end: int | None,
) -> tuple[int, int] | None:
    if mid_start is not None and mid_end is not None:
        lo, hi = max(1, mid_start), min(n, mid_end)
        return (lo, hi) if lo <= hi else None
    if mid_start is not None:
        lo = max(1, mid_start)
        hi = min(n, m - lo) if m > 0 else n
        return (lo, hi) if lo <= hi else None
    if frame_mode == "czl" and q_val is not None and m > 0:
        lo = m - 2 * q_val + 1
        hi = min(n, 2 * q_val - 1)
        if 1 <= lo <= hi <= n and lo <= (m // 2 + 1):
            return (lo, hi)
    if frame_mode == "midblock":
        lo = max(1, round(0.44 * n))
        hi = min(n, round(0.56 * n))
        return (lo, hi) if lo <= hi else None
    return None


def build_schur_cnf(
    n: int = 539,
    colors: int = 6,
    pal_mod: int | None = None,
    max_asym: int = 0,
    break_pairs: list[int] | None = None,
    auto_break_m3: bool = True,
    sumfree_mod: bool = False,
    sumfree_mod_value: int | None = None,
    amo: bool = True,
    frame_mode: str = "none",
    q_val: int | None = None,
    d_val: int | None = None,
    mid_start: int | None = None,
    mid_end: int | None = None,
    mid_color: int | None = None,
    pin_q: bool = True,
    pin_d: bool = True,
    starts: list[int] | None = None,
    sym_break: str = "auto",
    mod_hints: list[dict[str, Any]] | None = None,
    mod_hint_mode: str = "card",
    mod_hint_skip_mid: bool = False,
    pool_masks: dict[int, set[int]] | None = None,
    seed: int = 1,
) -> dict[str, Any]:
    """Construct DIMACS clauses and variable maps for structured Schur SAT."""
    if n < 1:
        raise ValueError(f"N must be >= 1 (got {n})")
    if colors < 1:
        raise ValueError(f"colors must be >= 1 (got {colors})")
    if max_asym < 0:
        raise ValueError(f"--max-asym must be >= 0 (got {max_asym})")

    effective_pal_mod = (n + 1) if pal_mod is None else pal_mod
    if effective_pal_mod < 0:
        raise ValueError(f"--pal-mod must be >= 0 (got {effective_pal_mod})")
    if max_asym > 0 and effective_pal_mod == 0:
        raise ValueError("--max-asym > 0 requires --pal-mod > 0")
    if max_asym > 0 and not amo:
        raise ValueError("--max-asym > 0 requires AMO clauses enabled (cannot use --no-amo)")

    # Determine explicitly decoupled pairs (x, M - x) for M % 3 == 0 (M/3 + M/3 = 2M/3) or --break-pair.
    use_folding = effective_pal_mod > 0 and max_asym == 0
    decoupled: set[int] = set()
    auto_broken_m3: list[int] | None = None
    if effective_pal_mod > 0:
        if break_pairs:
            for bp in break_pairs:
                if 1 <= bp <= n:
                    decoupled.add(bp)
                    mirror = effective_pal_mod - bp
                    if 1 <= mirror <= n:
                        decoupled.add(mirror)
        if use_folding and auto_break_m3 and (effective_pal_mod % 3 == 0):
            m3 = effective_pal_mod // 3
            m23 = 2 * m3
            if 1 <= m3 <= n and 1 <= m23 <= n:
                decoupled.add(m3)
                decoupled.add(m23)
                auto_broken_m3 = [m3, m23]

    # Map positions 1..N to variable-group IDs 0..num_pos_vars-1.
    pos_to_rep: list[int] = [-1] * (n + 1)
    rep_members: list[list[int]] = []
    if use_folding:
        for x in range(1, n + 1):
            p = effective_pal_mod - x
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
    next_var_id = num_pos_vars * colors + 1

    def alloc_var() -> int:
        nonlocal next_var_id
        v = next_var_id
        next_var_id += 1
        return v

    def var(x: int, c: int) -> int:
        return pos_to_rep[x] * colors + c

    clauses_set: set[tuple[int, ...]] = set()
    extra_clauses: list[list[int]] = []

    def add_clause(lits: list[int]) -> None:
        clauses_set.add(tuple(lits))

    # 1. ALO + optional pairwise AMO per position representative.
    for r in range(num_pos_vars):
        base = r * colors
        add_clause([base + c for c in range(1, colors + 1)])
        if amo:
            for c1 in range(1, colors + 1):
                for c2 in range(c1 + 1, colors + 1):
                    add_clause([-(base + c1), -(base + c2)])

    # 2. Standard Schur triples: 1 <= x <= y, x + y <= N (including x == y).
    for x in range(1, n // 2 + 1):
        rx = pos_to_rep[x]
        for y in range(x, n - x + 1):
            ry = pos_to_rep[y]
            rz = pos_to_rep[x + y]
            # Canonicalize literal tuple per color to avoid duplicate clauses under folding.
            if rx == ry == rz:
                # Impossible: all three collapsed to one var -> empty clause per color -> UNSAT.
                for c in range(1, colors + 1):
                    add_clause([-(rx * colors + c)])
            elif rx == ry:
                for c in range(1, colors + 1):
                    add_clause([-(rx * colors + c), -(rz * colors + c)])
            elif rx == rz:
                for c in range(1, colors + 1):
                    add_clause([-(rx * colors + c), -(ry * colors + c)])
            elif ry == rz:
                for c in range(1, colors + 1):
                    add_clause([-(rx * colors + c), -(ry * colors + c)])
            else:
                # Order literals deterministically to deduplicate folded triples.
                a, b, d = sorted((rx, ry, rz))
                for c in range(1, colors + 1):
                    add_clause([-(a * colors + c), -(b * colors + c), -(d * colors + c)])

    # 3. Optional cyclic modular sum-free constraints: x + y == z (mod M) with 1 <= z <= N.
    sf_mod = 0
    if sumfree_mod:
        sf_mod = sumfree_mod_value if sumfree_mod_value is not None else (
            effective_pal_mod if effective_pal_mod > 0 else n + 1
        )
        if sf_mod < 2:
            raise ValueError(f"sumfree modulus must be >= 2 (got {sf_mod})")
        for x in range(1, n + 1):
            rx = pos_to_rep[x]
            for y in range(x, n + 1):
                if x + y <= n:
                    continue
                z = (x + y) % sf_mod
                if 1 <= z <= n:
                    ry = pos_to_rep[y]
                    rz = pos_to_rep[z]
                    if rx == ry == rz:
                        for c in range(1, colors + 1):
                            add_clause([-(rx * colors + c)])
                    elif rx == ry or rx == rz or ry == rz:
                        uniq = sorted({rx, ry, rz})
                        for c in range(1, colors + 1):
                            add_clause([-(u * colors + c) for u in uniq])
                    else:
                        a, b, d = sorted((rx, ry, rz))
                        for c in range(1, colors + 1):
                            add_clause([-(a * colors + c), -(b * colors + c), -(d * colors + c)])

    # 4. Controlled asymmetry relaxation (--max-asym K_asym) when pal_mod > 0 and max_asym > 0.
    asym_pairs: list[tuple[int, int, int]] = []
    if effective_pal_mod > 0 and max_asym > 0:
        diff_lits: list[int] = []
        for x in range(1, n + 1):
            y = effective_pal_mod - x
            if x < y <= n and x not in decoupled:
                dp = alloc_var()
                diff_lits.append(dp)
                asym_pairs.append((x, y, dp))
                for c in range(1, colors + 1):
                    vx = var(x, c)
                    vy = var(y, c)
                    # c(x) != c(y) => dp = 1
                    extra_clauses.append([-vx, vy, dp])
                    extra_clauses.append([vx, -vy, dp])
                    # c(x) == c(y) => dp = 0 (eliminates spurious asymmetry budget waste)
                    extra_clauses.append([-vx, -vy, -dp])
        extra_clauses.extend(encode_sinz_atmost(diff_lits, max_asym, alloc_var))

    # Track domain restrictions before emitting unit clauses so contradictions are caught cleanly.
    allowed_per_pos: dict[int, set[int]] = {x: set(range(1, colors + 1)) for x in range(1, n + 1)}

    def forbid_pos_color(x: int, c: int) -> None:
        if 1 <= x <= n and 1 <= c <= colors:
            allowed_per_pos[x].discard(c)

    def force_pos_color(x: int, c: int) -> None:
        if 1 <= x <= n and 1 <= c <= colors:
            allowed_per_pos[x].intersection_update({c})

    # 5. Frame & Middle-block & Starts rules.
    m_for_frame = effective_pal_mod if effective_pal_mod > 0 else n + 1
    if frame_mode == "czl":
        q_eff = 151 if q_val is None else q_val
        d_eff = (38 if q_eff == 151 else 0) if d_val is None else d_val
    else:
        q_eff = q_val
        d_eff = 0 if d_val is None else d_val

    mid_col = colors if mid_color is None else mid_color
    if not (1 <= mid_col <= colors):
        raise ValueError(f"--mid-color must be in 1..{colors} (got {mid_col})")
    mid_range = _resolve_mid_range(n, m_for_frame, frame_mode, q_eff, mid_start, mid_end)

    def f_fold(x: int) -> int:
        if effective_pal_mod > 0 and 1 <= effective_pal_mod - x <= n:
            return min(x, effective_pal_mod - x)
        return min(x, m_for_frame - x) if m_for_frame - x >= 1 else x

    if frame_mode == "czl":
        assert q_eff is not None
        for x in range(1, n + 1):
            fx = f_fold(x)
            for j in range(1, min(5, colors)):
                if fx < j:
                    forbid_pos_color(x, j)
            if d_eff > 0 and colors >= 5:
                if fx < d_eff or (q_eff - d_eff < fx < q_eff):
                    forbid_pos_color(x, 5)
                if pin_d:
                    m_minus_2q = m_for_frame - 2 * q_eff
                    if fx == d_eff or (d_eff <= m_minus_2q <= (m_for_frame // 2) and fx == m_minus_2q):
                        force_pos_color(x, 5)
            if colors >= 6:
                if fx < q_eff:
                    forbid_pos_color(x, 6)
                if pin_q and fx == q_eff:
                    force_pos_color(x, 6)
        if mid_range is not None:
            for x in range(mid_range[0], mid_range[1] + 1):
                force_pos_color(x, mid_col)

    elif frame_mode == "midblock":
        if mid_range is not None:
            for x in range(mid_range[0], mid_range[1] + 1):
                force_pos_color(x, mid_col)
        if q_eff is not None and colors >= 6:
            for x in range(1, n + 1):
                fx = f_fold(x)
                if fx < q_eff:
                    forbid_pos_color(x, mid_col)
                elif pin_q and fx == q_eff:
                    force_pos_color(x, mid_col)

    elif frame_mode == "starts":
        if not starts:
            raise ValueError("--frame-mode starts requires --starts s1,s2,...,sK")
        if len(starts) != colors:
            raise ValueError(f"--starts must provide {colors} integers (got {len(starts)})")
        for col_idx, s_pos in enumerate(starts, start=1):
            if not (1 <= s_pos <= n):
                raise ValueError(f"Start position {s_pos} out of range 1..{n}")
            force_pos_color(s_pos, col_idx)
            for x in range(1, s_pos):
                forbid_pos_color(x, col_idx)
                if effective_pal_mod > 0:
                    mirror = effective_pal_mod - x
                    if 1 <= mirror <= n:
                        forbid_pos_color(mirror, col_idx)
        if mid_range is not None:
            for x in range(mid_range[0], mid_range[1] + 1):
                force_pos_color(x, mid_col)

    elif frame_mode != "none":
        raise ValueError(f"Unknown --frame-mode {frame_mode!r}")

    # 6. Candidate pool masks (--pool-json).
    if pool_masks is not None:
        for x, allowed in pool_masks.items():
            if 1 <= x <= n:
                allowed_per_pos[x].intersection_update(allowed)

    # 7. Modular residue hints (--mod-hint).
    rng = random.Random(seed)
    mod_hint_stats: list[dict[str, Any]] = []
    if mod_hints:
        for hint in mod_hints:
            m = hint["m"]
            res_set = hint["residues"]
            h_color = hint["color"]
            frac = hint["frac"]
            if not (1 <= h_color <= colors):
                raise ValueError(f"--mod-hint color {h_color} out of range 1..{colors}")
            matched_pos = []
            for x in range(1, n + 1):
                if mod_hint_skip_mid and mid_range is not None and mid_range[0] <= x <= mid_range[1]:
                    continue
                if (x % m) in res_set:
                    matched_pos.append(x)
            if frac >= 1.0 - 1e-12:
                for x in matched_pos:
                    force_pos_color(x, h_color)
                mod_hint_stats.append(
                    {"raw": hint["raw"], "mode": "full", "matched": len(matched_pos), "enforced": len(matched_pos)}
                )
            else:
                if mod_hint_mode == "sample":
                    k_pick = max(1, int(round(frac * len(matched_pos))))
                    picked = rng.sample(matched_pos, min(k_pick, len(matched_pos)))
                    for x in picked:
                        force_pos_color(x, h_color)
                    mod_hint_stats.append(
                        {"raw": hint["raw"], "mode": "sample", "matched": len(matched_pos), "enforced": len(picked)}
                    )
                else:
                    # Sinz cardinality lower bound over distinct position representatives.
                    rep_lits: list[int] = []
                    seen_reps: set[int] = set()
                    for x in matched_pos:
                        r = pos_to_rep[x]
                        if r not in seen_reps:
                            seen_reps.add(r)
                            rep_lits.append(r * colors + h_color)
                    req = max(1, int((frac * len(rep_lits)) + 0.999999))
                    extra_clauses.extend(encode_sinz_atleast(rep_lits, req, alloc_var))
                    mod_hint_stats.append(
                        {"raw": hint["raw"], "mode": "card", "matched_vars": len(rep_lits), "min_required": req}
                    )

    # 8. Symmetry breaking.
    eff_sym = sym_break
    if eff_sym == "auto":
        if starts:
            eff_sym = "starts"
        elif frame_mode == "none" and not mod_hints and pool_masks is None:
            eff_sym = "pair"
        else:
            eff_sym = "none"

    if eff_sym == "pair":
        if 1 <= n and 1 in allowed_per_pos[1]:
            force_pos_color(1, 1)
        if 2 <= n and 2 in allowed_per_pos[2]:
            force_pos_color(2, 2)
    elif eff_sym == "canonical":
        if 1 <= n:
            force_pos_color(1, 1)
        if 2 <= n and colors >= 2:
            force_pos_color(2, 2)
        # First-appearance precedence using seen[x][j] for j in 1..colors.
        if colors >= 3 and n >= 3:
            seen_vars: dict[tuple[int, int], int] = {}
            for x in range(1, n + 1):
                for j in range(1, colors + 1):
                    seen_vars[(x, j)] = alloc_var()
            # Base x=1
            extra_clauses.append([seen_vars[(1, 1)]])
            for j in range(2, colors + 1):
                extra_clauses.append([-seen_vars[(1, j)]])
            for x in range(2, n + 1):
                for j in range(1, colors + 1):
                    sxj = seen_vars[(x, j)]
                    s_prev = seen_vars[(x - 1, j)]
                    vxj = var(x, j)
                    extra_clauses.append([-s_prev, sxj])
                    extra_clauses.append([-vxj, sxj])
                    extra_clauses.append([-sxj, s_prev, vxj])
                for j in range(3, colors + 1):
                    if x < j:
                        forbid_pos_color(x, j)
                    else:
                        extra_clauses.append([-var(x, j), seen_vars[(x - 1, j - 1)]])
    elif eff_sym == "starts":
        if starts and frame_mode != "starts":
            if len(starts) != colors:
                raise ValueError(f"--starts must have {colors} entries")
            for col_idx, s_pos in enumerate(starts, start=1):
                force_pos_color(s_pos, col_idx)
                for x in range(1, s_pos):
                    forbid_pos_color(x, col_idx)
    elif eff_sym != "none":
        raise ValueError(f"Unknown --sym-break {eff_sym!r}")

    # 9. Emit domain-restriction unit clauses and detect empty domains early.
    empty_positions: list[int] = []
    rep_allowed: dict[int, set[int]] = {r: set(range(1, colors + 1)) for r in range(num_pos_vars)}
    for x in range(1, n + 1):
        rep_allowed[pos_to_rep[x]].intersection_update(allowed_per_pos[x])

    for r, allowed in rep_allowed.items():
        if not allowed:
            empty_positions.extend(rep_members[r])
        else:
            for c in range(1, colors + 1):
                if c not in allowed:
                    add_clause([-(r * colors + c)])

    all_clauses = [list(c) for c in sorted(clauses_set)] + extra_clauses
    num_vars = next_var_id - 1

    return {
        "n": n,
        "colors": colors,
        "pal_mod": effective_pal_mod,
        "max_asym": max_asym,
        "auto_broken_m3": auto_broken_m3,
        "decoupled_pairs": sorted(decoupled),
        "sumfree_mod": sf_mod,
        "frame_mode": frame_mode,
        "q": q_eff,
        "d": d_eff,
        "mid_range": mid_range,
        "sym_break": eff_sym,
        "mod_hint_stats": mod_hint_stats,
        "num_pos_vars": num_pos_vars,
        "num_vars": num_vars,
        "num_clauses": len(all_clauses),
        "pos_to_rep": pos_to_rep,
        "asym_pairs": asym_pairs,
        "empty_positions": sorted(empty_positions),
        "clauses": all_clauses,
    }


def decode_coloring(true_vars: set[int], cnf_meta: dict[str, Any]) -> list[int]:
    """Decode DIMACS positive literals into a 1-indexed coloring list."""
    n = cnf_meta["n"]
    k = cnf_meta["colors"]
    pos_to_rep = cnf_meta["pos_to_rep"]
    coloring: list[int] = []
    for x in range(1, n + 1):
        base = pos_to_rep[x] * k
        chosen = None
        for c in range(1, k + 1):
            if (base + c) in true_vars:
                chosen = c
                break
        if chosen is None:
            raise RuntimeError(f"Decoded model leaves position x={x} uncolored")
        coloring.append(chosen)
    return coloring


def run_sat_frame(
    *,
    n: int = 539,
    colors: int = 6,
    pal_mod: int | None = None,
    max_asym: int = 0,
    break_pairs: list[int] | None = None,
    auto_break_m3: bool = True,
    sumfree_mod: bool = False,
    sumfree_mod_value: int | None = None,
    amo: bool = True,
    frame_mode: str = "none",
    q_val: int | None = None,
    d_val: int | None = None,
    mid_start: int | None = None,
    mid_end: int | None = None,
    mid_color: int | None = None,
    pin_q: bool = True,
    pin_d: bool = True,
    starts: list[int] | None = None,
    sym_break: str = "auto",
    mod_hints: list[dict[str, Any]] | None = None,
    mod_hint_mode: str = "card",
    mod_hint_skip_mid: bool = False,
    pool_masks: dict[int, set[int]] | None = None,
    solver: str = "kissat",
    timeout_sec: float = 30.0,
    seed: int = 1,
    out_prefix: Path | None = None,
    save_on_sat: bool = True,
    dump_cnf: Path | None = None,
) -> dict[str, Any]:
    """Build CNF, solve with selected backend, decode, and double-verify if SAT."""
    t_enc0 = time.monotonic()
    cnf_meta = build_schur_cnf(
        n=n,
        colors=colors,
        pal_mod=pal_mod,
        max_asym=max_asym,
        break_pairs=break_pairs,
        auto_break_m3=auto_break_m3,
        sumfree_mod=sumfree_mod,
        sumfree_mod_value=sumfree_mod_value,
        amo=amo,
        frame_mode=frame_mode,
        q_val=q_val,
        d_val=d_val,
        mid_start=mid_start,
        mid_end=mid_end,
        mid_color=mid_color,
        pin_q=pin_q,
        pin_d=pin_d,
        starts=starts,
        sym_break=sym_break,
        mod_hints=mod_hints,
        mod_hint_mode=mod_hint_mode,
        mod_hint_skip_mid=mod_hint_skip_mid,
        pool_masks=pool_masks,
        seed=seed,
    )
    encode_time = time.monotonic() - t_enc0

    if cnf_meta["empty_positions"]:
        return {
            "status": "UNSAT",
            "reason": f"contradictory_domain_at_positions:{cnf_meta['empty_positions'][:10]}",
            "n": n,
            "colors": colors,
            "pal_mod": cnf_meta["pal_mod"],
            "max_asym": max_asym,
            "frame_mode": frame_mode,
            "num_vars": cnf_meta["num_vars"],
            "num_clauses": cnf_meta["num_clauses"],
            "encode_time_sec": encode_time,
            "wall_time_sec": 0.0,
            "decisions": 0,
            "conflicts": 0,
            "propagations": 0,
            "solver": solver,
        }

    solve_res = solve_clauses(
        cnf_meta["num_vars"],
        cnf_meta["clauses"],
        solver=solver,
        timeout_sec=timeout_sec,
        seed=seed,
        keep_cnf_path=dump_cnf,
    )

    summary: dict[str, Any] = {
        "status": solve_res["status"],
        "n": n,
        "colors": colors,
        "pal_mod": cnf_meta["pal_mod"],
        "max_asym": max_asym,
        "auto_broken_m3": cnf_meta["auto_broken_m3"],
        "decoupled_pairs": cnf_meta["decoupled_pairs"],
        "sumfree_mod": cnf_meta["sumfree_mod"],
        "frame_mode": frame_mode,
        "q": cnf_meta["q"],
        "d": cnf_meta["d"],
        "mid_range": cnf_meta["mid_range"],
        "sym_break": cnf_meta["sym_break"],
        "mod_hint_stats": cnf_meta["mod_hint_stats"],
        "num_pos_vars": cnf_meta["num_pos_vars"],
        "num_vars": cnf_meta["num_vars"],
        "num_clauses": cnf_meta["num_clauses"],
        "encode_time_sec": round(encode_time, 4),
        "wall_time_sec": round(float(solve_res["wall_time_sec"]), 4),
        "solver_time_sec": solve_res.get("solver_time_sec"),
        "decisions": solve_res.get("decisions"),
        "conflicts": solve_res.get("conflicts"),
        "propagations": solve_res.get("propagations"),
        "solver": solver,
        "seed": seed,
    }

    if solve_res["status"] == "SAT":
        coloring = decode_coloring(solve_res["true_vars"], cnf_meta)
        std_conflicts = find_schur_conflicts(coloring, sumfree_mod=0)
        pal_breaks, pal_total = count_pal_breaks(coloring, cnf_meta["pal_mod"])
        summary["schur_conflicts"] = len(std_conflicts)
        summary["pal_breaks"] = pal_breaks
        summary["pal_total_pairs"] = pal_total
        summary["class_sizes"] = [coloring.count(c) for c in range(1, colors + 1)]
        summary["world_record_candidate"] = bool(n >= 539 and colors == 6 and len(std_conflicts) == 0)

        if save_on_sat:
            if out_prefix is None:
                tag = (
                    f"sat_n{n}_k{colors}_m{cnf_meta['pal_mod']}_a{max_asym}_"
                    f"{frame_mode}_{solver}_s{seed}"
                )
                target_prefix = CHECKPOINTS_DIR / tag
            else:
                target_prefix = Path(out_prefix)

            meta_save = {
                "strategy": f"sat_frame:{frame_mode}",
                "solver": solver,
                "seed": seed,
                "pal_mod": cnf_meta["pal_mod"],
                "max_asym": max_asym,
                "sumfree_mod": cnf_meta["sumfree_mod"],
                "q": cnf_meta["q"],
                "d": cnf_meta["d"],
                "mid_range": list(cnf_meta["mid_range"]) if cnf_meta["mid_range"] else None,
                "pal_breaks": pal_breaks,
                "decisions": solve_res.get("decisions"),
                "solver_conflicts": solve_res.get("conflicts"),
                "propagations": solve_res.get("propagations"),
                "wall_time_sec": round(float(solve_res["wall_time_sec"]), 4),
            }
            save_res = save_coloring_checkpoint(
                target_prefix,
                coloring,
                k=colors,
                conflicts=len(std_conflicts),
                meta=meta_save,
                verify_if_zero=(len(std_conflicts) == 0),
            )
            summary["saved"] = save_res
            summary["coloring"] = coloring
        else:
            summary["coloring"] = coloring

    return summary


def build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Structural SAT encoder/solver for Schur colorings (CZL frame, mod-M palindromic/asym, hints, pools)."
    )
    p.add_argument("--n", type=int, default=539, help="Target domain {1..N} (default: 539)")
    p.add_argument("--colors", "-k", type=int, default=6, help="Number of colors K (default: 6)")
    p.add_argument(
        "--pal-mod",
        type=int,
        default=None,
        help="Palindromic modulus M (default: N+1; pass 0 to disable palindromic symmetry)",
    )
    p.add_argument(
        "--max-asym",
        type=int,
        default=0,
        help="Allow at most K_asym palindromic pairs (x, M-x) to differ via Sinz counter (default: 0 = exact)",
    )
    p.add_argument(
        "--break-pair",
        type=str,
        default=None,
        help="Comma-separated x positions whose palindromic pair (x, M-x) is decoupled/free",
    )
    p.add_argument(
        "--no-auto-break-m3",
        action="store_true",
        help="Do not auto-decouple mandatory (M/3, 2M/3) pair when M %% 3 == 0 in folded mode",
    )
    p.add_argument(
        "--sumfree-mod",
        action="store_true",
        help="Also forbid cyclic modular sum triples x + y == z (mod M) with 1 <= z <= N",
    )
    p.add_argument(
        "--sumfree-mod-value",
        type=int,
        default=None,
        help="Modulus M for --sumfree-mod (default: --pal-mod if >0 else N+1)",
    )
    p.add_argument(
        "--no-amo",
        action="store_true",
        help="Disable pairwise at-most-one clauses (allowed only when --max-asym 0)",
    )
    p.add_argument(
        "--frame-mode",
        choices=["none", "czl", "midblock", "starts"],
        default="none",
        help="Structural frame mode (default: none)",
    )
    p.add_argument("--Q", "--q", dest="q_val", type=int, default=None, help="Frame Q threshold (color 6 start)")
    p.add_argument("--d", dest="d_val", type=int, default=None, help="CZL frame d threshold (color 5 start)")
    p.add_argument("--mid-start", type=int, default=None, help="Middle block start (inclusive)")
    p.add_argument("--mid-end", type=int, default=None, help="Middle block end (inclusive)")
    p.add_argument("--mid-color", type=int, default=None, help="Middle block color (default: K)")
    p.add_argument("--no-pin-q", action="store_true", help="Do not force f(x)==Q to color 6 in frame")
    p.add_argument("--no-pin-d", action="store_true", help="Do not force f(x) in {d, M-2Q} to color 5 in CZL frame")
    p.add_argument("--starts", type=str, default=None, help="Comma-separated K class start positions, e.g. 1,2,4,5,6,145")
    p.add_argument(
        "--sym-break",
        choices=["auto", "none", "pair", "canonical", "starts"],
        default="auto",
        help="Symmetry breaking mode (default: auto)",
    )
    p.add_argument(
        "--mod-hint",
        action="append",
        default=[],
        help="Modular residue hint 'm:r1,r2,...:color[:frac]', repeatable",
    )
    p.add_argument("--mod-hint-frac", type=float, default=1.0, help="Default fraction for --mod-hint (default: 1.0)")
    p.add_argument(
        "--mod-hint-mode",
        choices=["card", "sample"],
        default="card",
        help="How partial-fraction mod hints are enforced (default: card via Sinz atleast)",
    )
    p.add_argument(
        "--mod-hint-skip-mid",
        action="store_true",
        help="Exclude [mid_start, mid_end] from --mod-hint enforcement",
    )
    p.add_argument("--pool-json", type=Path, default=None, help="Path to JSON candidate color pool/mask")
    p.add_argument("--pool-min-weight", type=float, default=0.0, help="Minimum weight threshold for weighted pools")
    p.add_argument(
        "--solver",
        choices=["kissat", "kissat_sat", "cadical", "cadical_sat", "cadical195", "cadical300", "kissat404"],
        default="kissat",
        help="SAT solver backend (default: kissat)",
    )
    p.add_argument("--timeout", type=float, default=30.0, help="Solver timeout in seconds (default: 30.0)")
    p.add_argument("--seed", type=int, default=1, help="RNG/solver seed (default: 1)")
    p.add_argument("--out-prefix", type=Path, default=None, help="Output prefix for SAT checkpoint (.txt/.json)")
    p.add_argument("--no-save", action="store_true", help="Do not write checkpoint files on SAT")
    p.add_argument("--dump-cnf", type=Path, default=None, help="Optional path to keep generated DIMACS CNF")
    p.add_argument("--json-only", action="store_true", help="Print compact JSON summary without coloring array")
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)

    starts_list = None
    if args.starts:
        starts_list = [int(tok.strip()) for tok in args.starts.split(",") if tok.strip()]
    break_pair_list = None
    if args.break_pair:
        break_pair_list = [int(tok.strip()) for tok in args.break_pair.split(",") if tok.strip()]

    mod_hints = [parse_mod_hint(spec, default_frac=args.mod_hint_frac) for spec in args.mod_hint]
    pool_masks = None
    if args.pool_json is not None:
        pool_masks = load_color_pool(args.pool_json, args.n, args.colors, min_weight=args.pool_min_weight)

    res = run_sat_frame(
        n=args.n,
        colors=args.colors,
        pal_mod=args.pal_mod,
        max_asym=args.max_asym,
        break_pairs=break_pair_list,
        auto_break_m3=not args.no_auto_break_m3,
        sumfree_mod=args.sumfree_mod,
        sumfree_mod_value=args.sumfree_mod_value,
        amo=not args.no_amo,
        frame_mode=args.frame_mode,
        q_val=args.q_val,
        d_val=args.d_val,
        mid_start=args.mid_start,
        mid_end=args.mid_end,
        mid_color=args.mid_color,
        pin_q=not args.no_pin_q,
        pin_d=not args.no_pin_d,
        starts=starts_list,
        sym_break=args.sym_break,
        mod_hints=mod_hints,
        mod_hint_mode=args.mod_hint_mode,
        mod_hint_skip_mid=args.mod_hint_skip_mid,
        pool_masks=pool_masks,
        solver=args.solver,
        timeout_sec=args.timeout,
        seed=args.seed,
        out_prefix=args.out_prefix,
        save_on_sat=not args.no_save,
        dump_cnf=args.dump_cnf,
    )

    printable = {k: v for k, v in res.items() if k != "coloring"}
    if args.json_only:
        print(json.dumps(printable))
    else:
        if res.get("world_record_candidate"):
            print("!!! WORLD RECORD CANDIDATE FOUND AND DOUBLE-VERIFIED !!!")
        print(json.dumps(printable, indent=2))
    return 0 if res["status"] == "SAT" else (1 if res["status"] == "UNSAT" else 3)


if __name__ == "__main__":
    raise SystemExit(main())
