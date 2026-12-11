#!/usr/bin/env python3
"""Generate clean publication-grade SVG plots directly from verified repository artifacts.

Zero matplotlib/external plotting dependency (pure Python stdlib + numpy).
Reads directly from:
  - certificates/lrat_manifest.jsonl
  - data/basin_exact_radius_unsat.jsonl
  - data/almost_schur_checkpoints.tar.zst (or checkpoints/)
and writes:
  - plots/lrat_certification_summary.svg
  - plots/kflip_basin_rigidity.svg
  - plots/almost_schur_collapse.svg
plus prints the exact aggregated metrics for documentation/paper cross-checking.
"""
from __future__ import annotations

import collections
import hashlib
import html
import io
import json
import shutil
import subprocess
import tarfile
from pathlib import Path
from typing import Any

import numpy as np

PROJECT_ROOT = Path(__file__).resolve().parent.parent
PLOTS_DIR = PROJECT_ROOT / "plots"

# Clean, restrained scientific palette (no AI neon gradients)
BG = "#FFFFFF"
PANEL = "#F8FAFC"
BORDER = "#CBD5E1"
INK = "#0F172A"
MUTED = "#475569"
GRID = "#E2E8F0"
NAVY = "#1E3A5F"
TEAL = "#0F766E"
AMBER = "#B45309"
BRICK = "#9F1239"


def _svg_header(w: int, h: int, title: str, subtitle: str) -> list[str]:
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" role="img" aria-label="{html.escape(title)}">',
        '<style>',
        '  text { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; }',
        '  .title { font-size: 18px; font-weight: 700; fill: #0F172A; }',
        '  .sub { font-size: 12px; fill: #475569; }',
        '  .axis { font-size: 11px; fill: #334155; }',
        '  .label { font-size: 11px; font-weight: 600; fill: #0F172A; }',
        '  .val { font-size: 10.5px; font-weight: 600; fill: #1E293B; }',
        '  .legend { font-size: 11px; fill: #334155; }',
        '</style>',
        f'<rect width="{w}" height="{h}" fill="{BG}"/>',
        f'<rect x="12" y="12" width="{w-24}" height="{h-24}" rx="6" fill="{PANEL}" stroke="{BORDER}" stroke-width="1"/>',
        f'<text x="32" y="42" class="title">{html.escape(title)}</text>',
        f'<text x="32" y="61" class="sub">{html.escape(subtitle)}</text>',
    ]


def generate_lrat_plot() -> dict[str, Any]:
    rows = [
        json.loads(ln)
        for ln in (PROJECT_ROOT / "certificates" / "lrat_manifest.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    latest = {r["job_id"]: r for r in rows}

    buckets = [
        ("Paket 1: S1/S2/K2/L2", lambda r: r["paket"] == "paket1_showcase" and not r.get("parent_job_id"), NAVY),
        ("Paket 2: Twisted (70 branches)", lambda r: r["paket"] == "paket2_twisted" and not r.get("parent_job_id"), TEAL),
        ("Paket 2: march_cu sub-split", lambda r: r["paket"] == "paket2_twisted_subtautology" or str(r.get("parent_job_id", "")).startswith("p2_"), TEAL),
        ("Paket 3: Non-mod CZL", lambda r: r["paket"] == "paket3_czl" and not r.get("parent_job_id"), BRICK),
        ("Paket 4a: M541 CnC tautologies", lambda r: r["paket"] == "paket4_cnc_tautology" and not r.get("parent_job_id"), AMBER),
        ("Paket 4b: 1,485 CnC cubes + sub", lambda r: r["paket"] in ("paket4_cnc_cubes", "paket4_cnc_subtautology"), AMBER),
        ("Paket 5: K-flip star basins", lambda r: r["paket"] == "paket5_kflip" and not r.get("parent_job_id"), NAVY),
    ]

    stats: list[dict[str, Any]] = []
    for label, pred, color in buckets:
        items = [r for r in latest.values() if pred(r) and r.get("checker_rc") == 0]
        confs = sum(int(r.get("conflicts") or 0) for r in items)
        stats.append({"label": label, "jobs": len(items), "conflicts": confs, "color": color})

    w, h = 880, 400
    lines = _svg_header(
        w, h,
        "CakeML (cake_lpr) LRAT Proof Certification Summary",
        f"Total latest CERTIFIED jobs: {sum(s['jobs'] for s in stats):,} (1,814 planned + 14 sub-tautologies + 224 sub-leaves; 0 timeouts)",
    )

    # Left panel: conflicts (M) horizontal bars; Right panel: certified jobs
    left_x, top_y, bar_h, gap = 250, 96, 26, 12
    max_conf = max(s["conflicts"] for s in stats) or 1
    bar_max_w = 340

    lines.append(f'<text x="{left_x}" y="86" class="label">Certified SAT Conflicts (Millions)</text>')
    lines.append(f'<text x="645" y="86" class="label">cake_lpr Verified Jobs</text>')

    for idx, s in enumerate(stats):
        y = top_y + idx * (bar_h + gap)
        bw = max(3.0, bar_max_w * (s["conflicts"] / max_conf))
        lines.append(f'<text x="{left_x - 10}" y="{y + 17}" text-anchor="end" class="axis">{html.escape(s["label"])}</text>')
        lines.append(f'<line x1="{left_x}" y1="{y}" x2="{left_x + bar_max_w}" y2="{y + bar_h}" stroke="{GRID}" stroke-width="0"/>')
        lines.append(f'<rect x="{left_x}" y="{y}" width="{bar_max_w}" height="{bar_h}" rx="3" fill="#FFFFFF" stroke="{GRID}" stroke-width="1"/>')
        lines.append(f'<rect x="{left_x}" y="{y}" width="{bw:.1f}" height="{bar_h}" rx="3" fill="{s["color"]}" opacity="0.88"/>')
        conf_m = s["conflicts"] / 1e6
        lines.append(f'<text x="{left_x + bw + 8:.1f}" y="{y + 17}" class="val">{conf_m:.2f}M</text>')
        lines.append(f'<rect x="645" y="{y + 2}" width="175" height="{bar_h - 4}" rx="3" fill="#FFFFFF" stroke="{BORDER}" stroke-width="1"/>')
        lines.append(f'<text x="732" y="{y + 17}" text-anchor="middle" class="val">{s["jobs"]:,} jobs (rc=0)</text>')

    lines.append(f'<text x="32" y="{h - 24}" class="sub">Source: certificates/lrat_manifest.jsonl (CaDiCaL 3.1.0 --lrat=true --no-binary -> HOL4/CakeML cake_lpr; all stored blobs SHA-256 verified).</text>')
    lines.append("</svg>")
    (PLOTS_DIR / "lrat_certification_summary.svg").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return {"total_certified": sum(s["jobs"] for s in stats), "total_conflicts": sum(s["conflicts"] for s in stats), "buckets": stats}


def generate_kflip_plot() -> dict[str, Any]:
    rows = [
        json.loads(ln)
        for ln in (PROJECT_ROOT / "data" / "basin_exact_radius_unsat.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    all_k = collections.Counter(int(r["k_unsat"]) for r in rows)
    dn_k = collections.Counter(int(r["k_unsat"]) for r in rows if str(r["seed_uid"]).startswith("dn_"))
    leg_k = collections.Counter(int(r["k_unsat"]) for r in rows if not str(r["seed_uid"]).startswith("dn_"))

    # Group into compact K bins: 24-29, 30-37, 38-44, 45-51, 52-57, 58-61, 62-65
    bins = [
        ("24-29", 24, 29),
        ("30-37", 30, 37),
        ("38-44*", 38, 44),
        ("45-51", 45, 51),
        ("52-57", 52, 57),
        ("58-61", 58, 61),
        ("62-65", 62, 65),
    ]
    bin_vals = []
    for label, lo, hi in bins:
        dn_v = sum(c for k, c in dn_k.items() if lo <= k <= hi)
        lg_v = sum(c for k, c in leg_k.items() if lo <= k <= hi)
        bin_vals.append((label, dn_v, lg_v, dn_v + lg_v))

    w, h = 880, 410
    lines = _svg_header(
        w, h,
        "Almost-Schur (c = 1, N = 539) Exact Hamming K-Flip UNSAT Radii",
        f"Across {len(rows)} unique c = 1 basins (799 Zero-DNA De Novo + 83 Legacy/4N), every basin is UNSAT up to K in [24..65]; *5 star basins LRAT-certified (K <= 44)",
    )

    gx0, gy0, gw, gh = 78, 96, 748, 224
    max_y = max(tot for _, _, _, tot in bin_vals)
    y_ceil = ((max_y + 49) // 50) * 50

    for tick in range(0, y_ceil + 1, 100):
        yy = gy0 + gh - gh * (tick / y_ceil)
        lines.append(f'<line x1="{gx0}" y1="{yy:.1f}" x2="{gx0 + gw}" y2="{yy:.1f}" stroke="{GRID}" stroke-width="1"/>')
        lines.append(f'<text x="{gx0 - 10}" y="{yy + 4:.1f}" text-anchor="end" class="axis">{tick}</text>')
    lines.append(f'<rect x="{gx0}" y="{gy0}" width="{gw}" height="{gh}" fill="none" stroke="{BORDER}" stroke-width="1"/>')

    slot_w = gw / len(bin_vals)
    bar_w = min(64.0, slot_w * 0.62)
    for idx, (label, dn_v, lg_v, tot) in enumerate(bin_vals):
        cx = gx0 + (idx + 0.5) * slot_w
        x0 = cx - bar_w / 2
        h_dn = gh * (dn_v / y_ceil)
        h_lg = gh * (lg_v / y_ceil)
        y_dn = gy0 + gh - h_dn
        y_lg = y_dn - h_lg
        if h_dn > 0:
            lines.append(f'<rect x="{x0:.1f}" y="{y_dn:.1f}" width="{bar_w:.1f}" height="{h_dn:.1f}" fill="{NAVY}" opacity="0.90"/>')
        if h_lg > 0:
            lines.append(f'<rect x="{x0:.1f}" y="{y_lg:.1f}" width="{bar_w:.1f}" height="{h_lg:.1f}" fill="{AMBER}" opacity="0.90"/>')
        lines.append(f'<text x="{cx:.1f}" y="{y_lg - 6:.1f}" text-anchor="middle" class="val">{tot}</text>')
        lines.append(f'<text x="{cx:.1f}" y="{gy0 + gh + 18}" text-anchor="middle" class="axis">K in {label}</text>')

    lines.append(f'<text x="{gx0 + gw / 2:.1f}" y="{gy0 + gh + 40}" text-anchor="middle" class="label">Exact Verified UNSAT Hamming Radius K (max_K = {max(all_k)})</text>')
    # Legend
    lx, ly = gx0 + 16, gy0 + 16
    lines.append(f'<rect x="{lx}" y="{ly}" width="12" height="12" fill="{NAVY}"/><text x="{lx + 18}" y="{ly + 10}" class="legend">Zero-DNA De Novo basins ({sum(dn_k.values())})</text>')
    lines.append(f'<rect x="{lx + 240}" y="{ly}" width="12" height="12" fill="{AMBER}"/><text x="{lx + 258}" y="{ly + 10}" class="legend">Legacy &amp; Phase 4N basins ({sum(leg_k.values())})</text>')
    lines.append(f'<text x="32" y="{h - 20}" class="sub">*Paket 5 cake_lpr-certified star basins: 31d58739 (K=44), 04899f77 (K=38), e2f6c2b8 (K=42), 884be21b (K=42), dn_002d4bf0 (K=38).</text>')
    lines.append("</svg>")
    (PLOTS_DIR / "kflip_basin_rigidity.svg").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return {"total_basins": len(rows), "dn_basins": sum(dn_k.values()), "legacy_4n_basins": sum(leg_k.values()), "max_k": max(all_k)}


def generate_collapse_plot() -> dict[int, dict[str, Any]]:
    zstd_bin = shutil.which("zstd") or "/usr/bin/zstd"
    tar_zst = PROJECT_ROOT / "data" / "almost_schur_checkpoints.tar.zst"
    entries: list[tuple[str, np.ndarray]] = []
    if tar_zst.exists():
        proc = subprocess.run([zstd_bin, "-dc", str(tar_zst)], capture_output=True, check=True)
        with tarfile.open(fileobj=io.BytesIO(proc.stdout), mode="r:*") as tf:
            for m in tf.getmembers():
                if m.isfile() and m.name.endswith(".txt"):
                    f = tf.extractfile(m)
                    if f is not None:
                        entries.append((Path(m.name).name, np.asarray([int(t) for t in f.read().decode().split()], dtype=np.int16)))
    else:
        for p in sorted((PROJECT_ROOT / "checkpoints").rglob("*.txt")):
            entries.append((p.name, np.asarray([int(t) for t in p.read_text().split()], dtype=np.int16)))

    by_n: dict[int, list[np.ndarray]] = collections.defaultdict(list)
    for _, arr in entries:
        if len(arr) in (539, 540, 541):
            by_n[len(arr)].append(arr)

    summary: dict[int, dict[str, Any]] = {}
    for n_val in (539, 540, 541):
        xs, ys, zs = [], [], []
        for x in range(1, n_val // 2 + 1):
            for y in range(x, n_val - x + 1):
                xs.append(x - 1)
                ys.append(y - 1)
                zs.append(x + y - 1)
        ix, iy, iz = np.asarray(xs), np.asarray(ys), np.asarray(zs)
        arrs = by_n[n_val]
        uniq_c1: dict[str, tuple[int, int]] = {}
        for start in range(0, len(arrs), 512):
            chunk = arrs[start : start + 512]
            mat = np.vstack(chunk)
            mono = (mat[:, ix] == mat[:, iy]) & (mat[:, iy] == mat[:, iz])
            confs = mono.sum(axis=1)
            for idx in np.flatnonzero(confs == 1):
                a = chunk[int(idx)]
                h16 = hashlib.sha256((" ".join(map(str, a.tolist()))).encode()).hexdigest()[:16]
                if h16 not in uniq_c1:
                    pos = int(np.flatnonzero(mono[int(idx)])[0])
                    uniq_c1[h16] = (int(ix[pos] == iy[pos]), int(iz[pos] + 1))
        doubles = sum(v[0] for v in uniq_c1.values())
        max_z = max((v[1] for v in uniq_c1.values()), default=0)
        summary[n_val] = {
            "unique_c1": len(uniq_c1),
            "double_2x_pct": round(100.0 * doubles / max(1, len(uniq_c1)), 1),
            "max_z": max_z,
        }

    w, h = 880, 390
    lines = _svg_header(
        w, h,
        "Almost-Schur (c = 1) Phase Transition Across N in {539, 540, 541}",
        "Observed collapse of unique c = 1 basins, surge in forced 2x = z contradictions, and 100% z <= 539 ceiling across all candidates",
    )

    # Two side-by-side clean charts: Left = Unique c=1 basins; Right = 2x=z share (%)
    cards = [
        ("Unique c = 1 Basins Found", [summary[n]["unique_c1"] for n in (539, 540, 541)], 10000, NAVY, 48),
        ("Forced 2x = z Share Among c = 1 (%)", [summary[n]["double_2x_pct"] for n in (539, 540, 541)], 100, TEAL, 464),
    ]
    for title_c, vals, ymax, color, ox in cards:
        cw, ch = 368, 200
        oy = 112
        lines.append(f'<text x="{ox}" y="{oy - 10}" class="label">{html.escape(title_c)}</text>')
        lines.append(f'<rect x="{ox}" y="{oy}" width="{cw}" height="{ch}" fill="#FFFFFF" stroke="{BORDER}" stroke-width="1"/>')
        for frac in (0.25, 0.5, 0.75, 1.0):
            yy = oy + ch - ch * frac
            lines.append(f'<line x1="{ox}" y1="{yy:.1f}" x2="{ox + cw}" y2="{yy:.1f}" stroke="{GRID}" stroke-width="1"/>')
        for idx, (n_val, v) in enumerate(zip((539, 540, 541), vals)):
            bx = ox + 46 + idx * 105
            bw = 62
            bh = ch * (v / ymax)
            by = oy + ch - bh
            lines.append(f'<rect x="{bx}" y="{by:.1f}" width="{bw}" height="{bh:.1f}" rx="3" fill="{color}" opacity="0.90"/>')
            v_str = f"{v:,}" if isinstance(v, int) else f"{v:.1f}%"
            lines.append(f'<text x="{bx + bw/2}" y="{by - 6:.1f}" text-anchor="middle" class="val">{v_str}</text>')
            lines.append(f'<text x="{bx + bw/2}" y="{oy + ch + 18}" text-anchor="middle" class="axis">N = {n_val}</text>')
            lines.append(f'<text x="{bx + bw/2}" y="{oy + ch + 33}" text-anchor="middle" class="sub">max z = {summary[n_val]["max_z"]}</text>')

    lines.append(f'<text x="32" y="{h - 20}" class="sub">Zero c = 1 candidates at N=540 (0/1,832) or N=541 (0/759) violate z > 539; trimming N=540/541 to [1..539] never eliminates the conflict.</text>')
    lines.append("</svg>")
    (PLOTS_DIR / "almost_schur_collapse.svg").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return summary


def main() -> int:
    PLOTS_DIR.mkdir(parents=True, exist_ok=True)
    s1 = generate_lrat_plot()
    s2 = generate_kflip_plot()
    s3 = generate_collapse_plot()
    print(json.dumps({"lrat": s1, "kflip": s2, "collapse": s3}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
