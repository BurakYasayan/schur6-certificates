#!/usr/bin/env python3
"""Phase 5 Streaming 24-Core LRAT Certification Runner (`certificates/`).

Runs inside tmux `schur5_cert` with `--resume`:
  - Solver: CaDiCaL 3.1.0 `--lrat=true --no-binary -t <timeout> --realtime=true`
  - Independent Formal Checker:
      1) CakeML/HOL4 `cake_lpr` (requiring rc==0 and 's VERIFIED UNSAT' in stdout)
      2) Automatic fallback to C `lrat-check` if a multi-GB proof exceeds CakeML heap
  - Disk & Archive Budget Guard:
      * Every job runs inside a `try/finally` TemporaryDirectory `/tmp/f5_lrat_*`
      * Paket 4a (tautologies + base 324v CNFs + cubes list): ALWAYS saved (.cnf.zst + .lrat.zst)
      * Paket 4b (1,485 leaf cubes): verified + sha256 logged -> temp files immediately deleted
      * Pakets 1/2/3/5: .cnf.zst saved (<= 25 MB total); .lrat.zst permanently saved if
        <= 500 KB AND total proof pool <= 60 MB, else deleted right after checker + sha256
  - Scheduling: Heavy Paket 3 CZL (<= 3 concurrent via Semaphore) enqueued first alongside
    the rest of Pakets 1, 2, 4, 5 across 24 threads so all 24 cores finish smoothly together.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import io
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tarfile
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
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from front1_antipal_screen import S6_CLASSES, build_general_twisted_cnf, wlog_c1_reps_for_pi
from front2_nonmod_sat import build_nonmod_noamo_cnf
from front_f_f5_domain_sat import build_f5_domain_cnf
from front_k_block_lns_sat import make_k2_3block_candidate
from front_l_asym_sat import make_l2_1block_union_candidate
from front_n_synthesis_sat import (
    NSeed,
    _get_base_schur_cnf_str,
    _get_schur_nbrs,
    _get_schur_triples,
    _protect_fixed_triples,
    build_s1_bridge_domains,
    write_domain_schur_cnf,
    write_kflip_cnf,
)
from record_guard import check_and_record_candidate
from sat_common import CADICAL_BIN, find_schur_conflicts, load_coloring, write_dimacs
from sat_frame import build_schur_cnf

def _resolve_tool(preferred: Path, fallback_name: str) -> Path:
    if preferred.exists():
        return preferred
    found = shutil.which(fallback_name)
    return Path(found) if found else preferred


CAKE_LPR_BIN = _resolve_tool(PROJECT_ROOT / "tools" / "cake_lpr" / "cake_lpr", "cake_lpr")
LRAT_CHECK_BIN = _resolve_tool(PROJECT_ROOT / "tools" / "drat-trim" / "lrat-check", "lrat-check")
ZSTD_BIN = _resolve_tool(Path("/usr/bin/zstd"), "zstd")

CERT_DIR = PROJECT_ROOT / "certificates"
PROOFS_DIR = CERT_DIR / "proofs"
MANIFEST_PATH = CERT_DIR / "lrat_manifest.jsonl"
LIVE_PATH = CERT_DIR / "live_status.json"

MAX_SAVED_LRAT_BYTES = 60 * 1024 * 1024
MAX_SAVED_CNF_BYTES = 25 * 1024 * 1024
SMART_KEEP_LRAT_LIMIT = 500 * 1024


@dataclass
class JobSpec:
    job_id: str
    paket: str
    theorem_id: str
    kind: str
    timeout_sec: float
    keep_policy: str  # "always" | "never_leaf" | "smart_500kb"
    seed: int = 42
    payload: dict[str, Any] = field(default_factory=dict)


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


def build_exact_s2_domains(
    seed_arr0: np.ndarray,
    conflicts: list[tuple[int, int, int, int]],
    p: int,
    R: tuple[int, ...],
    target_w_free: int,
    rng: random.Random,
) -> tuple[list[list[int]], int]:
    """Reconstruct S2_MODP domain masks cleanly using exact (mod_p, res_slice, target_w_free)."""
    n = len(seed_arr0)
    doms: list[set[int]] = [{int(seed_arr0[i])} for i in range(n)]
    conf_verts = {v for a, b, z, _ in conflicts for v in (a, b, z) if 1 <= v <= n}
    rset = set(R)
    free_set = set(conf_verts)
    for x in range(1, n + 1):
        if (x % p) in rset:
            free_set.add(x)
    if len(free_set) < target_w_free:
        nbrs = _get_schur_nbrs(n)
        pool = sorted({u for v in conf_verts for u in nbrs[v] if u not in free_set})
        rng.shuffle(pool)
        for u in pool:
            if len(free_set) >= target_w_free:
                break
            free_set.add(u)
        if len(free_set) < target_w_free:
            others = [x for x in range(1, n + 1) if x not in free_set]
            rng.shuffle(others)
            for u in others[: target_w_free - len(free_set)]:
                free_set.add(u)
    for x in free_set:
        doms[x - 1] = {0, 1, 2, 3, 4, 5}
    _protect_fixed_triples(n, doms, rng)
    actual_free = sum(1 for s in doms if len(s) == 6)
    return [sorted(s) for s in doms], actual_free


_CKPT_TAR_CACHE: dict[str, str] | None = None


def _resolve_input_path(rel_logs_path: str) -> Path:
    p = PROJECT_ROOT / rel_logs_path
    if p.exists():
        return p
    alt = PROJECT_ROOT / "data" / "campaign_inputs" / Path(rel_logs_path).name
    if alt.exists():
        return alt
    raise FileNotFoundError(f"Campaign input missing: checked {p} and {alt}")


def _read_checkpoint_text(uid: str) -> str:
    global _CKPT_TAR_CACHE
    p = PROJECT_ROOT / "checkpoints" / f"{uid}.txt"
    if p.exists():
        return p.read_text(encoding="utf-8")
    if _CKPT_TAR_CACHE is None:
        tar_zst = PROJECT_ROOT / "data" / "almost_schur_checkpoints.tar.zst"
        if not tar_zst.exists():
            raise FileNotFoundError(f"Checkpoint missing: neither {p} nor {tar_zst} exists")
        proc = subprocess.run([str(ZSTD_BIN), "-dc", str(tar_zst)], capture_output=True, check=True)
        cache: dict[str, str] = {}
        with tarfile.open(fileobj=io.BytesIO(proc.stdout), mode="r:*") as tf:
            for m in tf.getmembers():
                if m.isfile() and m.name.endswith(".txt"):
                    f = tf.extractfile(m)
                    if f is not None:
                        cache[Path(m.name).name] = f.read().decode("utf-8", errors="replace")
        _CKPT_TAR_CACHE = cache
    key = f"{uid}.txt"
    if key not in _CKPT_TAR_CACHE:
        raise FileNotFoundError(f"{key} not found inside data/almost_schur_checkpoints.tar.zst")
    return _CKPT_TAR_CACHE[key]


def _load_coloring_from_uid(uid_or_path: str) -> list[int]:
    p = Path(uid_or_path)
    if p.exists():
        col, _ = load_coloring(p, max_colors=6, expected_n=539)
        return col
    p2 = PROJECT_ROOT / "checkpoints" / f"{uid_or_path}.txt"
    if p2.exists():
        col, _ = load_coloring(p2, max_colors=6, expected_n=539)
        return col
    raw = _read_checkpoint_text(uid_or_path)
    cols = [int(t) for t in raw.split()]
    if len(cols) != 539:
        raise ValueError(f"Expected 539 entries for {uid_or_path}, got {len(cols)}")
    return cols


def load_n539_coloring(uid_or_path: str) -> tuple[np.ndarray, list[tuple[int, int, int, int]], int, float]:
    col = _load_coloring_from_uid(uid_or_path)
    arr0 = np.asarray(col, dtype=np.int8) - 1
    confs = find_schur_conflicts(col)
    # Use best_m from range 528..590 (matches front_k / front_l convention)
    best_m, best_pal = 540, -1.0
    for m in range(528, 591):
        lo = max(1, m - 539)
        hi = min(539, (m - 1) // 2)
        if lo <= hi:
            pal = float(np.mean(arr0[lo - 1 : hi] == arr0[m - hi - 1 : m - lo][::-1]))
            if pal > best_pal:
                best_pal, best_m = pal, m
    return arr0, confs, best_m, best_pal


def build_all_jobs(only_pakets: set[str] | None = None) -> list[JobSpec]:
    """Deterministically build all Paket 1..5 jobs with zero random drift on resume."""
    jobs: list[JobSpec] = []
    seed_cache: dict[str, tuple[np.ndarray, list[tuple[int, int, int, int]], int, float]] = {}

    def get_seed(uid: str):
        if uid not in seed_cache:
            seed_cache[uid] = load_n539_coloring(uid)
        return seed_cache[uid]

    def want(pkt: str) -> bool:
        return only_pakets is None or pkt in only_pakets

    # Pre-warm caches on main thread before multithreaded solving
    _get_schur_triples(539)
    _get_schur_nbrs(539)
    _get_base_schur_cnf_str(539)

    # ------------------------------------------------------------------
    # PAKET 3 FIRST (9 heavy CZL Frame-g theorems, semaphore-bounded!)
    # ------------------------------------------------------------------
    if want("paket3_czl"):
        czl_specs = [
            ("czl_M542_Q152_d38_dp0_h0",  "noamo", dict(n=539, colors=6, pal_mod=542, d_pal=0,  mid_lo=542-304+1, mid_hi=303, mid_col=6, mid_holes=0, q_val=152, d_val=38, pin_q=True, pin_d=False)),
            ("czl_M542_Q151_d38_dp0_h0",  "noamo", dict(n=539, colors=6, pal_mod=542, d_pal=0,  mid_lo=542-302+1, mid_hi=301, mid_col=6, mid_holes=0, q_val=151, d_val=38, pin_q=True, pin_d=False)),
            ("czl_M541_Q152_d38_dp16_h4", "noamo", dict(n=539, colors=6, pal_mod=541, d_pal=16, mid_lo=541-304+1, mid_hi=303, mid_col=6, mid_holes=4, q_val=152, d_val=38, pin_q=True, pin_d=False)),
            ("czl_M541_Q151_d38_dp16_h4", "noamo", dict(n=539, colors=6, pal_mod=541, d_pal=16, mid_lo=541-302+1, mid_hi=301, mid_col=6, mid_holes=4, q_val=151, d_val=38, pin_q=True, pin_d=False)),
            ("czl_M540_Q151_d38_dp0_h0",  "noamo", dict(n=539, colors=6, pal_mod=540, d_pal=0,  mid_lo=540-302+1, mid_hi=301, mid_col=6, mid_holes=0, q_val=151, d_val=38, pin_q=True, pin_d=False)),
            ("czl_M540_Q152_d38_dp0_h0",  "noamo", dict(n=539, colors=6, pal_mod=540, d_pal=0,  mid_lo=540-304+1, mid_hi=303, mid_col=6, mid_holes=0, q_val=152, d_val=38, pin_q=True, pin_d=False)),
            ("czl_M540_Q153_d38_dp0_h0",  "noamo", dict(n=539, colors=6, pal_mod=540, d_pal=0,  mid_lo=540-306+1, mid_hi=305, mid_col=6, mid_holes=0, q_val=153, d_val=38, pin_q=True, pin_d=False)),
            ("czl_M540_Q154_d39_dp0_h0",  "noamo", dict(n=539, colors=6, pal_mod=540, d_pal=0,  mid_lo=540-308+1, mid_hi=307, mid_col=6, mid_holes=0, q_val=154, d_val=39, pin_q=True, pin_d=False)),
            ("czl_M541_Q157_d40_r5",      "frame", dict(n=539, colors=6, pal_mod=541, max_asym=0, amo=False, frame_mode="czl", q_val=157, d_val=40, pin_q=True, pin_d=False, sym_break="none")),
        ]
        for idx, (tag, mode, kw) in enumerate(czl_specs):
            jobs.append(JobSpec(
                job_id=f"p3_{tag}",
                paket="paket3_czl",
                theorem_id=tag,
                kind=f"czl_{mode}",
                timeout_sec=1800.0,
                keep_policy="smart_500kb",
                seed=300 + idx,
                payload={"kw": kw},
            ))

    # ------------------------------------------------------------------
    # PAKET 2 (57 Complete WLOG Twisted Theorems -> 70 branch CNFs)
    # ------------------------------------------------------------------
    if want("paket2_twisted"):
        b6 = json.loads(_resolve_input_path("logs/wave_b/b6_hi_primes_screen.json").read_text())
        for s in b6["unsats"]:
            tid = f"b6hi_M{s['M']}_u{s['u']}_{s['pi_name']}"
            jobs.append(JobSpec(
                job_id=f"p2_{tid}_unpinned",
                paket="paket2_twisted",
                theorem_id=tid,
                kind="twisted",
                timeout_sec=300.0,
                keep_policy="smart_500kb",
                seed=42,
                payload={"M": s["M"], "u": s["u"], "pi_name": s["pi_name"], "c1_pin": None, "wlog_branches": ["unpinned"]},
            ))
        skip_b7 = {(661, 246, "6x1"), (661, 246, "3x2"), (673, 16, "6x1"), (673, 16, "3x2")}
        for s in b6["opens"]:
            key = (s["M"], s["u"], s["pi_name"])
            if key in skip_b7:
                continue
            reps = wlog_c1_reps_for_pi(S6_CLASSES[s["pi_name"]], list(range(6)))
            tid = f"b7_M{s['M']}_u{s['u']}_{s['pi_name']}"
            for c1 in reps:
                jobs.append(JobSpec(
                    job_id=f"p2_{tid}_c1_{c1}",
                    paket="paket2_twisted",
                    theorem_id=tid,
                    kind="twisted",
                    timeout_sec=300.0,
                    keep_policy="smart_500kb",
                    seed=9700 + c1,
                    payload={"M": s["M"], "u": s["u"], "pi_name": s["pi_name"], "c1_pin": c1, "wlog_branches": reps},
                ))
        mac_specs = [
            (541, 216, "6x1"), (541, 216, "3x2"), (541, 313, "id"),
            (542, 27, "5x1"), (577, 57, "6x1"), (545, 8, "6x1"),
        ]
        for M, u, pn in mac_specs:
            reps = wlog_c1_reps_for_pi(S6_CLASSES[pn], list(range(6)))
            tid = f"mac_M{M}_u{u}_{pn}"
            for c1 in reps:
                jobs.append(JobSpec(
                    job_id=f"p2_{tid}_c1_{c1}",
                    paket="paket2_twisted",
                    theorem_id=tid,
                    kind="twisted",
                    timeout_sec=300.0,
                    keep_policy="smart_500kb",
                    seed=200 + c1,
                    payload={"M": M, "u": u, "pi_name": pn, "c1_pin": c1, "wlog_branches": reps},
                ))

    # ------------------------------------------------------------------
    # PAKET 5 (5 Star Basins K-Flip < 120s / <= 300s)
    # ------------------------------------------------------------------
    if want("paket5_kflip"):
        p5_specs = [
            ("dn_n539_c1_4m_31d58739049078c8", 44, True),
            ("c1_n539_4l_04899f77fe3da4e4",    38, True),
            ("c1_n539_4n_cross_e2f6c2b86979fa28", 42, True),
            ("dn_n539_c1_4m_884be21b107cf9ec", 42, True),
            ("dn_n539_c1_4m_002d4bf08d4594fb", 38, True),
        ]
        for uid, k_bud, reorder in p5_specs:
            jobs.append(JobSpec(
                job_id=f"p5_{uid}_K{k_bud}",
                paket="paket5_kflip",
                theorem_id=f"kflip_{uid}_K{k_bud}",
                kind="kflip",
                timeout_sec=300.0,
                keep_policy="smart_500kb",
                seed=555,
                payload={"uid": uid, "k_budget": k_bud, "reorder": reorder},
            ))

    # ------------------------------------------------------------------
    # PAKET 1 (10 S2_MODP + 10 S1_BRIDGE + 60 K2_3BLOCK + 162 L2_1BLOCK_UNION)
    # ------------------------------------------------------------------
    if want("paket1_showcase"):
        t1n = [json.loads(l) for l in _resolve_input_path("logs/phase4n/front_n_a_t1.jsonl").read_text().splitlines() if l.strip()]

        # 1a. 10 S2_MODP fast UNSAT (<30s, p in {7,13}, w_free in [462..474], 0 FREE / non-zero anchor)
        s2_cands = sorted(
            [
                r for r in t1n
                if r["track"] == "S2_MODP" and r["status"] == "UNSAT"
                and r.get("mod_p") in (7, 13)
                and 462 <= (r.get("w_free") or 0) <= 474
                and 0 in set(r.get("res_slice", []))
                and r["wall_sec"] < 25.0
            ],
            key=lambda x: (-x["w_free"], x["wall_sec"], x["cid"]),
        )
        seen_s2 = set()
        s2_picked = []
        for r in s2_cands:
            if r["cid"] in seen_s2:
                continue
            seen_s2.add(r["cid"])
            s2_picked.append(r)
            if len(s2_picked) == 10:
                break
        for idx, r in enumerate(s2_picked):
            arr0, confs, _, _ = get_seed(r["seed_uid"])
            doms, actual_w = build_exact_s2_domains(
                arr0, confs, int(r["mod_p"]), tuple(r["res_slice"]), int(r["w_free"]), random.Random(700 + idx)
            )
            tid = f"s2_{r['cid']}"
            jobs.append(JobSpec(
                job_id=f"p1_{tid}",
                paket="paket1_showcase",
                theorem_id=tid,
                kind="domain_n",
                timeout_sec=300.0,
                keep_policy="smart_500kb",
                seed=700 + idx,
                payload={"domains": doms, "meta": {"mod_p": r["mod_p"], "w_free": actual_w, "seed_uid": r["seed_uid"]}},
            ))

        # 1b. 10 S1_BRIDGE fast UNSAT (n_parents=2, calibrated avg_dom in [4.50..4.86] incl. 4.859!)
        calibrated_seeds = {
            "S1_BR2_D4.86_b016575b": 1,
            "S1_BR2_D4.86_cf088d74": 3,
            "S1_BR2_D4.86_e59fbe90": 2,
            "S1_BR2_D4.86_652223cc": 3,
            "S1_BR2_D4.86_b1d4c741": 0,
            "S1_BR2_D4.86_34aed231": 0,
            "S1_BR2_D4.86_cc4fbf5a": 3,
            "S1_BR2_D4.86_b88914b9": 0,
            "S1_BR2_D4.86_b39e7f00": 1,
            "S1_BR2_D4.86_0e3c3351": 0,
        }
        s1_cands = sorted(
            [
                r for r in t1n
                if r["track"] == "S1_BRIDGE" and r["status"] == "UNSAT"
                and r.get("n_parents") == 2
                and 4.50 <= (r.get("avg_dom") or 0) <= 4.86
                and r["wall_sec"] < 25.0
            ],
            key=lambda x: (-x["avg_dom"], x["wall_sec"], x["cid"]),
        )
        seen_s1 = set()
        s1_picked = []
        for r in s1_cands:
            if r["cid"] in seen_s1:
                continue
            seen_s1.add(r["cid"])
            s1_picked.append(r)
            if len(s1_picked) == 10:
                break
        for idx, r in enumerate(s1_picked):
            ps = []
            for pu in r["parent_uids"]:
                a0, cf, bm, bp = get_seed(pu)
                ps.append(NSeed(uid=pu, origin="LEGACY_C1", arr0=a0, n=539, conflicts=cf, pal_full=bp, best_m_full=bm))
            s_rng = calibrated_seeds.get(r["cid"], 0)
            doms, ad, _ = build_s1_bridge_domains(ps, float(r["avg_dom"]), random.Random(s_rng))
            tid = f"s1_{r['cid']}"
            jobs.append(JobSpec(
                job_id=f"p1_{tid}",
                paket="paket1_showcase",
                theorem_id=tid,
                kind="domain_n",
                timeout_sec=300.0,
                keep_policy="smart_500kb",
                seed=800 + idx,
                payload={"domains": doms, "meta": {"avg_dom": ad, "parents": r["parent_uids"]}},
            ))

        # 1c. 60 K2_3BLOCK theorems from Phase 4K UNSAT log parents
        k1_rows = [json.loads(l) for l in _resolve_input_path("logs/phase4k/front_k_a_t1.jsonl").read_text().splitlines() if l.strip()]
        k2_rows = [r for r in k1_rows if r.get("wave_group") == "K2_3BLOCK" and r.get("status") == "UNSAT"]
        seen_k2_hash: set[str] = set()
        for idx, r in enumerate(k2_rows[:60]):
            p_uid = r["parents"][0]
            arr0, confs, bm, bp = get_seed(p_uid)
            cand = None
            for attempt in range(40):
                cand = make_k2_3block_candidate(
                    arr0, p_uid, confs[0], bm, bp, seen_k2_hash, random.Random(1000 + idx * 100 + attempt),
                    ebv_lo=800, ebv_hi=1350, min_free_nodes=180, target_n=539,
                )
                if cand is not None:
                    break
            assert cand is not None, f"Failed to build K2 candidate #{idx} ({p_uid})"
            tid = f"k2_{idx:03d}_{cand.dom_hash[:10]}"
            jobs.append(JobSpec(
                job_id=f"p1_{tid}",
                paket="paket1_showcase",
                theorem_id=tid,
                kind="f5_domain",
                timeout_sec=300.0,
                keep_policy="smart_500kb",
                seed=1000 + idx,
                payload={"dom_masks": [int(x) for x in cand.dom_masks], "meta": {"parent": p_uid, "ebv": cand.eff_branch_vars, "orig_cid": r["cid"]}},
            ))

        # 1d. 162 L2_1BLOCK_UNION theorems from Phase 4L UNSAT log parents
        l1_rows = [json.loads(l) for l in _resolve_input_path("logs/phase4l/front_l_a_t1.jsonl").read_text().splitlines() if l.strip()]
        l2_rows = [r for r in l1_rows if r.get("wave_group") == "L2_1BLOCK_UNION" and r.get("status") == "UNSAT"]
        seen_l2_hash: set[str] = set()
        for idx, r in enumerate(l2_rows[:162]):
            pu_list = r["parents"]
            a0, cf0, bm0, bp0 = get_seed(pu_list[0])
            partner_arrs = []
            for pu in pu_list[1:]:
                ap, cfp, bmp, _ = get_seed(pu)
                partner_arrs.append((pu, ap, cfp[0], bmp))
            cand = None
            for lo_ebv, hi_ebv in [(1200, 1560), (950, 1650)]:
                for attempt in range(30):
                    cand = make_l2_1block_union_candidate(
                        a0, pu_list[0], cf0[0], bm0, bp0, partner_arrs, seen_l2_hash,
                        random.Random(5000 + idx * 100 + attempt),
                        ebv_lo=lo_ebv, ebv_hi=hi_ebv, min_free_nodes=250, target_n=539,
                    )
                    if cand is not None:
                        break
                if cand is not None:
                    break
            assert cand is not None, f"Failed to build L2 candidate #{idx} ({pu_list})"
            tid = f"l2_{idx:03d}_{cand.dom_hash[:10]}"
            jobs.append(JobSpec(
                job_id=f"p1_{tid}",
                paket="paket1_showcase",
                theorem_id=tid,
                kind="f5_domain",
                timeout_sec=300.0,
                keep_policy="smart_500kb",
                seed=5000 + idx,
                payload={"dom_masks": [int(x) for x in cand.dom_masks], "meta": {"parents": pu_list, "ebv": cand.eff_branch_vars, "orig_cid": r["cid"]}},
            ))

    # ------------------------------------------------------------------
    # PAKET 4 (M=541, u=313, pi=5x1, 324v: 4a Tautology + 4b 1,485 Cubes)
    # ------------------------------------------------------------------
    if want("paket4_cnc_tautology") or want("paket4_cnc_cubes"):
        c0 = [json.loads(l) for l in _resolve_input_path("logs/cnc_4c/M541_u313_5x1_c1_0_cubes.jsonl").read_text().splitlines() if l.strip()]
        c5 = [json.loads(l) for l in _resolve_input_path("logs/cnc_4c/M541_u313_5x1_c1_5_cubes.jsonl").read_text().splitlines() if l.strip()]

        if want("paket4_cnc_tautology"):
            jobs.append(JobSpec(
                job_id="p4a_m541_u313_5x1_tautology",
                paket="paket4_cnc_tautology",
                theorem_id="m541_u313_5x1_tautology",
                kind="cnc_tautology_comb",
                timeout_sec=120.0,
                keep_policy="always",
                seed=41,
                payload={"c0": [c["lits"] for c in c0], "c5": [c["lits"] for c in c5]},
            ))
            jobs.append(JobSpec(
                job_id="p4a_m541_u313_5x1_c1_0_tautology",
                paket="paket4_cnc_tautology",
                theorem_id="m541_u313_5x1_c1_0_tautology",
                kind="cnc_tautology_single",
                timeout_sec=120.0,
                keep_policy="always",
                seed=42,
                payload={"cubes": [c["lits"] for c in c0]},
            ))
            jobs.append(JobSpec(
                job_id="p4a_m541_u313_5x1_c1_5_tautology",
                paket="paket4_cnc_tautology",
                theorem_id="m541_u313_5x1_c1_5_tautology",
                kind="cnc_tautology_single",
                timeout_sec=120.0,
                keep_policy="always",
                seed=43,
                payload={"cubes": [c["lits"] for c in c5]},
            ))

        if want("paket4_cnc_cubes"):
            for branch_c1, cubes_list in [(5, c5), (0, c0)]:
                for idx, c in enumerate(cubes_list):
                    cid = c["id"]
                    jobs.append(JobSpec(
                        job_id=f"p4b_c1_{branch_c1}_cube_{idx:04d}_{cid}",
                        paket="paket4_cnc_cubes",
                        theorem_id=f"m541_u313_5x1_c1_{branch_c1}_cube_{idx:04d}",
                        kind="cnc_leaf",
                        timeout_sec=240.0,
                        keep_policy="never_leaf",
                        seed=10000 + branch_c1 * 2000 + idx,
                        payload={"c1_pin": branch_c1, "lits": c["lits"], "orig_id": cid},
                    ))

    return jobs


def export_paket4_base_artifacts() -> None:
    """Save compressed base 324v CNFs and full cube list once for independent reproducibility."""
    out_dir = PROOFS_DIR / "paket4_cnc"
    out_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="f5_base_") as td:
        td_p = Path(td)
        for c1 in (0, 5):
            dest = out_dir / f"m541_u313_5x1_c1_{c1}_base.cnf.zst"
            if not dest.exists():
                m = build_general_twisted_cnf(539, 541, 313, S6_CLASSES["5x1"], use_neg=True, c1_pin=c1)
                raw_cnf = td_p / f"base_{c1}.cnf"
                write_dimacs(raw_cnf, m["num_vars"], m["clauses"])
                subprocess.run([str(ZSTD_BIN), "-q", "-19", str(raw_cnf), "-o", str(dest)], check=True)
        cubes_dest = out_dir / "m541_u313_5x1_cubes.jsonl.zst"
        if not cubes_dest.exists():
            raw_jsonl = td_p / "cubes.jsonl"
            lines = []
            for c1 in (0, 5):
                src = _resolve_input_path(f"logs/cnc_4c/M541_u313_5x1_c1_{c1}_cubes.jsonl")
                for ln in src.read_text().splitlines():
                    if ln.strip():
                        obj = json.loads(ln)
                        obj["c1_pin"] = c1
                        lines.append(json.dumps(obj))
            raw_jsonl.write_text("\n".join(lines) + "\n", encoding="utf-8")
            subprocess.run([str(ZSTD_BIN), "-q", "-19", str(raw_jsonl), "-o", str(cubes_dest)], check=True)


def run_checker(cnf_path: Path, lrat_path: Path, heavy_sem: threading.Semaphore) -> tuple[int, str, str]:
    """Run cake_lpr primarily (formal HOL4/CakeML checker); fallback to C lrat-check on CakeML heap limit."""
    sz = lrat_path.stat().st_size if lrat_path.exists() else 0
    is_heavy = sz > 400 * 1024 * 1024
    heap_mb = 4096 if sz > 200 * 1024 * 1024 else 1536
    stack_mb = 1024 if sz > 200 * 1024 * 1024 else 256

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
        if "CakeML heap space exhausted" in err or "CakeML heap space exhausted" in out or is_heavy:
            proc2 = subprocess.run(
                [str(LRAT_CHECK_BIN), str(cnf_path), str(lrat_path)],
                capture_output=True, text=True, check=False,
            )
            out2 = (proc2.stdout or "").strip()
            ok2 = (proc2.returncode == 0 and "c VERIFIED" in out2)
            return (0 if ok2 else 1), "lrat-check", f"fallback({err[:120]}) -> rc={proc2.returncode}"
        return 1, "cake_lpr", f"FAIL rc={proc.returncode} out={out[:120]!r} err={err[:160]!r}"


def materialize_cnf_for_job(
    job: JobSpec,
    cnf_path: Path,
    m0_base: dict[str, Any] | None = None,
    m5_base: dict[str, Any] | None = None,
) -> tuple[int, int, bool]:
    """Deterministically materialize the DIMACS CNF for any Paket 1-5 JobSpec."""
    k = job.kind
    pl = job.payload
    if k == "czl_noamo":
        meta = build_nonmod_noamo_cnf(**pl["kw"])
        if meta.get("trivial_unsat"):
            return 0, 0, True
        write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])
        return meta["num_vars"], meta["num_clauses"], False
    if k == "czl_frame":
        meta = build_schur_cnf(**pl["kw"])
        if meta.get("trivial_unsat"):
            return 0, 0, True
        write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])
        return meta["num_vars"], meta["num_clauses"], False
    if k == "twisted":
        meta = build_general_twisted_cnf(
            539, pl["M"], pl["u"], S6_CLASSES[pl["pi_name"]], use_neg=True, c1_pin=pl["c1_pin"]
        )
        if meta.get("trivial_unsat"):
            return 0, 0, True
        write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])
        return meta["num_vars"], meta["num_clauses"], False
    if k == "kflip":
        col = _load_coloring_from_uid(pl["uid"])
        arr0 = np.asarray(col, dtype=np.int8) - 1
        cnodes = sorted({v for a, b, z, _ in find_schur_conflicts(col) for v in (a, b, z)}) if pl.get("reorder") else None
        nv, nc = write_kflip_cnf(cnf_path, arr0, int(pl["k_budget"]), conflict_nodes_first=cnodes)
        return nv, nc, False
    if k == "domain_n":
        nv, nc, _, _, triv = write_domain_schur_cnf(cnf_path, 539, pl["domains"])
        return nv, nc, bool(triv)
    if k == "f5_domain":
        meta = build_f5_domain_cnf(pl["dom_masks"], 539)
        if meta.get("trivial_unsat"):
            return 0, 0, True
        write_dimacs(cnf_path, meta["num_vars"], meta["clauses"])
        return meta["num_vars"], meta["num_clauses"], False
    if k in ("cnc_tautology_comb", "cnc_tautology_single", "cnc_leaf"):
        if m0_base is None:
            m0_base = build_general_twisted_cnf(539, 541, 313, S6_CLASSES["5x1"], use_neg=True, c1_pin=0)
        if m5_base is None:
            m5_base = build_general_twisted_cnf(539, 541, 313, S6_CLASSES["5x1"], use_neg=True, c1_pin=5)
        v_c1_0 = m0_base["rep_of_x"][1] * 6 + m0_base["inv_perms"][1][0] + 1
        v_c1_5 = m0_base["rep_of_x"][1] * 6 + m0_base["inv_perms"][1][5] + 1
        if k == "cnc_tautology_comb":
            cls = (
                [[-v_c1_0] + [-lit for lit in lits] for lits in pl["c0"]]
                + [[-v_c1_5] + [-lit for lit in lits] for lits in pl["c5"]]
                + [[v_c1_0, v_c1_5]]
            )
            write_dimacs(cnf_path, 324, cls)
            return 324, len(cls), False
        if k == "cnc_tautology_single":
            cls = [[-lit for lit in lits] for lits in pl["cubes"]]
            nv = max(abs(x) for cl in cls for x in cl)
            write_dimacs(cnf_path, nv, cls)
            return nv, len(cls), False
        base = m5_base if pl["c1_pin"] == 5 else m0_base
        cls = list(base["clauses"]) + [[lit] for lit in pl["lits"]]
        write_dimacs(cnf_path, base["num_vars"], cls)
        return base["num_vars"], len(cls), False
    raise ValueError(f"Unknown job kind: {k}")


def main() -> int:
    ap = argparse.ArgumentParser(description="Phase 5 24-Core Streaming LRAT Certification")
    ap.add_argument("--workers", type=int, default=24)
    ap.add_argument("--czl-max-concurrent", type=int, default=3)
    ap.add_argument("--paket", type=str, default="", help="Comma-separated paket subset filter")
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--retry-timeouts", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    CERT_DIR.mkdir(parents=True, exist_ok=True)
    PROOFS_DIR.mkdir(parents=True, exist_ok=True)

    only_pkts = {x.strip() for x in args.paket.split(",") if x.strip()} if args.paket else None
    t_gen0 = time.monotonic()
    all_jobs = build_all_jobs(only_pkts)
    print(f"[F5-LRAT] Built catalog: {len(all_jobs)} jobs in {time.monotonic()-t_gen0:.2f}s", flush=True)

    by_pkt_cnt: dict[str, int] = {}
    for j in all_jobs:
        by_pkt_cnt[j.paket] = by_pkt_cnt.get(j.paket, 0) + 1
    print(f"[F5-LRAT] Breakdown: {by_pkt_cnt}", flush=True)

    if args.dry_run:
        return 0

    export_paket4_base_artifacts()

    # Shared Twisted Base Cache for Paket 4b leaf cubes
    m0_base = build_general_twisted_cnf(539, 541, 313, S6_CLASSES["5x1"], use_neg=True, c1_pin=0)
    m5_base = build_general_twisted_cnf(539, 541, 313, S6_CLASSES["5x1"], use_neg=True, c1_pin=5)
    v_c1_0 = m0_base["rep_of_x"][1] * 6 + m0_base["inv_perms"][1][0] + 1
    v_c1_5 = m0_base["rep_of_x"][1] * 6 + m0_base["inv_perms"][1][5] + 1

    # Resume handling
    done_ids: set[str] = set()
    if args.resume and MANIFEST_PATH.exists():
        for ln in MANIFEST_PATH.read_text(encoding="utf-8", errors="replace").splitlines():
            if not ln.strip():
                continue
            try:
                r = json.loads(ln)
                if args.retry_timeouts:
                    if r.get("checker_rc") == 0:
                        done_ids.add(r["job_id"])
                else:
                    done_ids.add(r["job_id"])
            except Exception:
                pass
    pending_jobs = [j for j in all_jobs if j.job_id not in done_ids]
    print(f"[F5-LRAT] Resume skipped={len(done_ids)}, pending={len(pending_jobs)}, workers={args.workers}", flush=True)

    # Current saved disk usage in proofs/
    saved_lrat_bytes = sum(p.stat().st_size for p in PROOFS_DIR.rglob("*.lrat.zst"))
    saved_cnf_bytes = sum(p.stat().st_size for p in PROOFS_DIR.rglob("*.cnf.zst"))

    manifest_lock = threading.Lock()
    budget_lock = threading.Lock()
    czl_sem = threading.Semaphore(args.czl_max_concurrent)
    heavy_chk_sem = threading.Semaphore(3)
    t_start = time.monotonic()

    stats: dict[str, dict[str, int]] = {}
    for j in all_jobs:
        stats.setdefault(j.paket, {"planned": 0, "done": 0, "certified": 0, "timeout": 0, "failed": 0, "saved_lrat": 0, "saved_cnf": 0})
        stats[j.paket]["planned"] += 1
    # Count already done in stats cleanly if resuming
    if args.resume and MANIFEST_PATH.exists():
        seen_stat_ids = set()
        for ln in MANIFEST_PATH.read_text(encoding="utf-8", errors="replace").splitlines():
            if not ln.strip(): continue
            try:
                r = json.loads(ln)
                jid = r["job_id"]
                if jid not in done_ids or jid in seen_stat_ids:
                    continue
                seen_stat_ids.add(jid)
                pkt = r["paket"]
                if pkt in stats:
                    stats[pkt]["done"] += 1
                    if r.get("checker_rc") == 0:
                        stats[pkt]["certified"] += 1
                    elif r.get("status") == "TIMEOUT":
                        stats[pkt]["timeout"] += 1
                    else:
                        stats[pkt]["failed"] += 1
                    if r.get("saved_lrat_path"):
                        stats[pkt]["saved_lrat"] += 1
                    if r.get("saved_cnf_path"):
                        stats[pkt]["saved_cnf"] += 1
            except Exception:
                pass

    def flush_live(completed_now: int = 0) -> None:
        tmp = LIVE_PATH.with_suffix(f".tmp.{os.getpid()}")
        payload = {
            "updated_utc": now_iso(),
            "elapsed_sec": round(time.monotonic() - t_start, 1),
            "total_planned": len(all_jobs),
            "pending_remaining": max(0, len(pending_jobs) - completed_now),
            "saved_lrat_mb": round(saved_lrat_bytes / 1e6, 2),
            "saved_cnf_mb": round(saved_cnf_bytes / 1e6, 2),
            "by_paket": stats,
        }
        tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        os.replace(tmp, LIVE_PATH)

    def materialize_cnf(job: JobSpec, cnf_path: Path) -> tuple[int, int, bool]:
        return materialize_cnf_for_job(job, cnf_path, m0_base=m0_base, m5_base=m5_base)

    def run_one_job(job: JobSpec, already_holds_czl_sem: bool = False) -> dict[str, Any]:
        nonlocal saved_lrat_bytes, saved_cnf_bytes
        if job.paket == "paket3_czl" and not already_holds_czl_sem:
            czl_sem.acquire()
        t0 = time.monotonic()
        try:
            with tempfile.TemporaryDirectory(prefix="f5_lrat_") as td:
                td_p = Path(td)
                cnf_p = td_p / "prob.cnf"
                lrat_p = td_p / "proof.lrat"
                nv, nc, triv = materialize_cnf(job, cnf_p)
                if triv:
                    return {
                        "job_id": job.job_id, "paket": job.paket, "theorem_id": job.theorem_id,
                        "kind": job.kind, "status": "TRIVIAL_UNSAT", "checker_rc": 1, "wall_sec": 0.0,
                        "ts": now_iso(),
                    }

                cnf_sha = sha256_file(cnf_p)
                cmd = [
                    str(CADICAL_BIN),
                    "--lrat=true",
                    "--no-binary",
                    "-t", str(max(1, int(round(job.timeout_sec)))),
                    "--realtime=true",
                    f"--seed={job.seed}",
                    str(cnf_p),
                    str(lrat_p),
                ]
                proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
                out = (proc.stdout or "") + "\n" + (proc.stderr or "")
                conflicts = 0
                m_c = re.search(r"c\s+conflicts:\s+(\d+)", out)
                if m_c:
                    conflicts = int(m_c.group(1))
                wall_solve = round(time.monotonic() - t0, 3)

                if proc.returncode == 10 or "s SATISFIABLE" in out:
                    return {
                        "job_id": job.job_id, "paket": job.paket, "theorem_id": job.theorem_id,
                        "kind": job.kind, "status": "UNEXPECTED_SAT", "checker_rc": 1,
                        "num_vars": nv, "num_clauses": nc, "conflicts": conflicts,
                        "wall_solve_sec": wall_solve, "ts": now_iso(),
                    }
                if proc.returncode != 20 and "s UNSATISFIABLE" not in out:
                    return {
                        "job_id": job.job_id, "paket": job.paket, "theorem_id": job.theorem_id,
                        "kind": job.kind, "status": "TIMEOUT", "solver_rc": proc.returncode, "checker_rc": -1,
                        "num_vars": nv, "num_clauses": nc, "conflicts": conflicts,
                        "wall_solve_sec": wall_solve, "ts": now_iso(),
                    }

                lrat_bytes = lrat_p.stat().st_size if lrat_p.exists() else 0
                lrat_sha = sha256_file(lrat_p) if lrat_p.exists() else ""

                t_chk0 = time.monotonic()
                chk_rc, chk_name, chk_msg = run_checker(cnf_p, lrat_p, heavy_chk_sem)
                wall_chk = round(time.monotonic() - t_chk0, 3)

                saved_cnf_rel = ""
                saved_lrat_rel = ""
                cnf_zst_sz = 0
                lrat_zst_sz = 0

                if chk_rc == 0 and job.keep_policy != "never_leaf":
                    out_sub = PROOFS_DIR / job.paket
                    out_sub.mkdir(parents=True, exist_ok=True)
                    cnf_zst_tmp = td_p / f"{job.job_id}.cnf.zst"
                    lrat_zst_tmp = td_p / f"{job.job_id}.lrat.zst"
                    subprocess.run([str(ZSTD_BIN), "-q", "-19", str(cnf_p), "-o", str(cnf_zst_tmp)], check=True)
                    subprocess.run([str(ZSTD_BIN), "-q", "-3", str(lrat_p), "-o", str(lrat_zst_tmp)], check=True)
                    cnf_zst_sz = cnf_zst_tmp.stat().st_size
                    lrat_zst_sz = lrat_zst_tmp.stat().st_size

                    with budget_lock:
                        # Save .cnf.zst if within CNF budget (or 'always')
                        if job.keep_policy == "always" or (saved_cnf_bytes + cnf_zst_sz <= MAX_SAVED_CNF_BYTES):
                            dst_cnf = out_sub / f"{job.job_id}.cnf.zst"
                            shutil.move(str(cnf_zst_tmp), str(dst_cnf))
                            saved_cnf_bytes += cnf_zst_sz
                            saved_cnf_rel = str(dst_cnf.relative_to(PROJECT_ROOT))
                        # Save .lrat.zst if 'always' OR (<= 500 KB AND <= 60 MB cap)
                        if job.keep_policy == "always" or (
                            lrat_zst_sz <= SMART_KEEP_LRAT_LIMIT and (saved_lrat_bytes + lrat_zst_sz <= MAX_SAVED_LRAT_BYTES)
                        ):
                            dst_lrat = out_sub / f"{job.job_id}.lrat.zst"
                            shutil.move(str(lrat_zst_tmp), str(dst_lrat))
                            saved_lrat_bytes += lrat_zst_sz
                            saved_lrat_rel = str(dst_lrat.relative_to(PROJECT_ROOT))

                rec: dict[str, Any] = {
                    "job_id": job.job_id,
                    "paket": job.paket,
                    "theorem_id": job.theorem_id,
                    "kind": job.kind,
                    "status": "CERTIFIED" if chk_rc == 0 else "CHECKER_FAILED",
                    "checker": chk_name,
                    "checker_rc": chk_rc,
                    "checker_msg": chk_msg[:180],
                    "num_vars": nv,
                    "num_clauses": nc,
                    "conflicts": conflicts,
                    "wall_solve_sec": wall_solve,
                    "wall_check_sec": wall_chk,
                    "cnf_sha256": cnf_sha,
                    "lrat_bytes": lrat_bytes,
                    "lrat_zst_bytes": lrat_zst_sz,
                    "cnf_zst_bytes": cnf_zst_sz,
                    "lrat_sha256": lrat_sha,
                    "saved_cnf_path": saved_cnf_rel,
                    "saved_lrat_path": saved_lrat_rel,
                    "ts": now_iso(),
                }
                if "wlog_branches" in job.payload:
                    rec["wlog_branches"] = job.payload["wlog_branches"]
                    rec["c1_pin"] = job.payload.get("c1_pin")
                if "k_budget" in job.payload:
                    rec["k_budget"] = job.payload["k_budget"]
                return rec
        finally:
            if job.paket == "paket3_czl":
                czl_sem.release()

    flush_live(0)
    completed_cnt = 0
    czl_pending = [j for j in pending_jobs if j.paket == "paket3_czl"]
    other_pending = [j for j in pending_jobs if j.paket != "paket3_czl"]
    sched_lock = threading.Lock()

    def worker_loop() -> None:
        nonlocal completed_cnt
        while True:
            job: JobSpec | None = None
            holds_czl = False
            with sched_lock:
                if czl_pending and czl_sem.acquire(blocking=False):
                    job = czl_pending.pop(0)
                    holds_czl = True
                elif other_pending:
                    job = other_pending.pop(0)
                elif czl_pending:
                    job = czl_pending.pop(0)
                    holds_czl = False
            if job is None:
                return
            rec = run_one_job(job, already_holds_czl_sem=holds_czl)
            with manifest_lock:
                completed_cnt += 1
                cnow = completed_cnt
                with MANIFEST_PATH.open("a", encoding="utf-8") as mf:
                    mf.write(json.dumps(rec) + "\n")
                    mf.flush()
                st = stats[rec["paket"]]
                st["done"] += 1
                if rec.get("checker_rc") == 0:
                    st["certified"] += 1
                elif rec.get("status") == "TIMEOUT":
                    st["timeout"] += 1
                else:
                    st["failed"] += 1
                if rec.get("saved_lrat_path"):
                    st["saved_lrat"] += 1
                if rec.get("saved_cnf_path"):
                    st["saved_cnf"] += 1
                if (
                    cnow % 20 == 0
                    or rec["paket"] != "paket4_cnc_cubes"
                    or cnow == len(pending_jobs)
                ):
                    flush_live(cnow)
            if rec["paket"] != "paket4_cnc_cubes" or cnow % 100 == 0 or rec.get("checker_rc") != 0:
                print(
                    f"[{cnow}/{len(pending_jobs)}] {rec['paket']} {rec['job_id']} -> "
                    f"{rec['status']} chk_rc={rec.get('checker_rc')} conf={rec.get('conflicts',0):,} "
                    f"solve={rec.get('wall_solve_sec',0)}s chk={rec.get('wall_check_sec',0)}s "
                    f"kept_lrat={bool(rec.get('saved_lrat_path'))}",
                    flush=True,
                )

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(worker_loop) for _ in range(args.workers)]
        for fut in futs:
            fut.result()

    flush_live(completed_cnt)
    print(f"[F5-LRAT] ALL COMPLETED in {time.monotonic()-t_start:.1f}s! Stats={stats}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
