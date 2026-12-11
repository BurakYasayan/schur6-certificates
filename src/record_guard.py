#!/usr/bin/env python3
"""Strict double-verification guard, automatic 1..539 prefix catcher, and c=1 pool feeder.

Red Line #1: NEVER write unverified or draft files into records/ or lean/.
Every N >= 539 c=0 candidate is first written to checkpoints/, double-verified via
BOTH src/verify.py --count-all AND ./src/verify --count-all (rc == 0, conflicts == 0),
and ONLY THEN atomically copied into records/ with a WORLD_RECORD_FOUND.flag sentinel.

Red Line #4: Whenever N > 539 and conflicts <= 10, automatically inspect coloring[:539].
If all conflicts touch only positions > 539, coloring[:539] is a c=0 world record!
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Sequence

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from sat_common import (
    CHECKPOINTS_DIR,
    PROJECT_ROOT,
    double_verify,
    find_schur_conflicts,
    save_coloring_checkpoint,
)

RECORDS_DIR = PROJECT_ROOT / "records"
RECORD_FLAG = RECORDS_DIR / "WORLD_RECORD_FOUND.flag"
C1_FEED_LOG = PROJECT_ROOT / "logs" / "c1_feed.jsonl"


def world_record_found() -> bool:
    """Return True if a verified N >= 539 c=0 world record flag exists."""
    return RECORD_FLAG.exists()


def coloring_hash(coloring: Sequence[int]) -> str:
    data = bytes(int(c) for c in coloring)
    return hashlib.sha256(data).hexdigest()[:16]


def _promote_verified_record(
    coloring: Sequence[int],
    k: int,
    source: str,
    meta: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Write to checkpoints/, double-verify strictly, and promote to records/ ONLY on rc==0."""
    n = len(coloring)
    h = coloring_hash(coloring)
    tag = f"candidate_n{n}_k{k}_c0_{source}_{h}"
    stage_prefix = CHECKPOINTS_DIR / tag
    saved = save_coloring_checkpoint(
        stage_prefix,
        coloring,
        k,
        conflicts=0,
        meta={"source": source, **(meta or {})},
        verify_if_zero=True,
    )
    if not saved.get("verified_ok", False):
        raise RuntimeError(f"Staging double-verify failed for {stage_prefix}: {saved}")

    # Double-check independently on staging txt AND json before touching records/
    v_txt = double_verify(saved["txt_path"], expected_n=n, max_colors=k, count_all=True)
    v_json = double_verify(saved["json_path"], expected_n=n, max_colors=k, count_all=True)
    if not (v_txt["ok"] and v_json["ok"]):
        raise RuntimeError(f"Independent verify failed: txt={v_txt} json={v_json}")

    RECORDS_DIR.mkdir(parents=True, exist_ok=True)
    rec_base = RECORDS_DIR / f"RECORD_s{k}_{n}_{source}_{h}"
    rec_txt = rec_base.with_suffix(".txt")
    rec_json = rec_base.with_suffix(".json")
    tmp_txt = RECORDS_DIR / f".tmp_{rec_txt.name}.{os.getpid()}"
    tmp_json = RECORDS_DIR / f".tmp_{rec_json.name}.{os.getpid()}"

    shutil.copy2(saved["txt_path"], tmp_txt)
    shutil.copy2(saved["json_path"], tmp_json)
    os.replace(tmp_txt, rec_txt)
    os.replace(tmp_json, rec_json)

    # Final double-verify directly on records/ files
    fv_txt = double_verify(rec_txt, expected_n=n, max_colors=k, count_all=True)
    fv_json = double_verify(rec_json, expected_n=n, max_colors=k, count_all=True)
    if not (fv_txt["ok"] and fv_json["ok"]):
        rec_txt.unlink(missing_ok=True)
        rec_json.unlink(missing_ok=True)
        raise RuntimeError(f"Final records/ verify failed! Cleaned up: {fv_txt} {fv_json}")

    flag_payload = {
        "N": n,
        "colors": k,
        "conflicts": 0,
        "source": source,
        "hash": h,
        "record_txt": str(rec_txt),
        "record_json": str(rec_json),
        "verify_txt": fv_txt,
        "verify_json": fv_json,
        "timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    tmp_flag = RECORDS_DIR / f".tmp_flag.{os.getpid()}"
    tmp_flag.write_text(json.dumps(flag_payload, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp_flag, RECORD_FLAG)

    # Also write RECORD_FOUND.md at project root ONLY after records/ double-verification passes
    rec_md = PROJECT_ROOT / "RECORD_FOUND.md"
    rec_md.write_text(
        f"# WORLD RECORD FOUND: S({k}) >= {n}\n\n"
        f"- **Timestamp (UTC):** {flag_payload['timestamp']}\n"
        f"- **N:** `{n}` | **Colors:** `{k}` | **Conflicts:** `0` (`x = y` included)\n"
        f"- **Source:** `{source}`\n"
        f"- **SHA256-16:** `{h}`\n"
        f"- **Locked Record (txt):** `{rec_txt}`\n"
        f"- **Locked Record (json):** `{rec_json}`\n"
        f"- **Double-Verify (verify.py + ./src/verify):** `rc=0, total_conflicts=0` CONFIRMED!\n",
        encoding="utf-8",
    )
    return {
        "record_found": True,
        "record_n": n,
        "record_txt": str(rec_txt),
        "record_json": str(rec_json),
        "verify_txt": fv_txt,
        "verify_json": fv_json,
    }


def check_and_record_candidate(
    coloring: Sequence[int],
    k: int = 6,
    source: str = "wave4b",
    meta: dict[str, Any] | None = None,
    save_c1: bool = True,
) -> dict[str, Any]:
    """Evaluate a coloring for N >= 539 record, 1..539 prefix record, or new c=1 checkpoint."""
    n = len(coloring)
    confs = find_schur_conflicts(coloring)
    c_total = len(confs)
    out: dict[str, Any] = {
        "N": n,
        "colors": k,
        "conflicts": c_total,
        "record_found": False,
        "prefix_record_found": False,
        "saved_c1": None,
    }

    # 1. Exact world record N >= 539, c == 0
    if c_total == 0 and n >= 539 and k == 6:
        rec = _promote_verified_record(coloring, k=k, source=source, meta=meta)
        out.update(rec)
        return out

    # 2. Automatic 1..539 prefix catcher (Red Line #4)
    if n > 539 and c_total <= 10 and k == 6:
        prefix_confs = [t for t in confs if t[2] <= 539]
        if len(prefix_confs) == 0:
            prefix539 = list(coloring[:539])
            rec = _promote_verified_record(
                prefix539,
                k=k,
                source=f"{source}_prefix539_from_{n}",
                meta={"orig_n": n, "orig_conflicts": c_total, **(meta or {})},
            )
            out.update(rec)
            out["prefix_record_found"] = True
            return out

    # 3. Unique c=1 pool capture for Front 3 & Front 4
    if save_c1 and c_total == 1 and n >= 539 and k == 6:
        h = coloring_hash(coloring)
        existing = list(CHECKPOINTS_DIR.glob(f"c1_n{n}_*_{h}.txt"))
        if not existing:
            prefix = CHECKPOINTS_DIR / f"c1_n{n}_4b_{h}"
            saved = save_coloring_checkpoint(
                prefix,
                coloring,
                k=k,
                conflicts=1,
                meta={
                    "source": source,
                    "first_conflict": list(confs[0]),
                    **(meta or {}),
                },
                verify_if_zero=False,
            )
            out["saved_c1"] = saved["txt_path"]
            C1_FEED_LOG.parent.mkdir(parents=True, exist_ok=True)
            entry = {
                "ts": time.time(),
                "N": n,
                "hash": h,
                "path": saved["txt_path"],
                "conflict": list(confs[0]),
                "source": source,
            }
            with C1_FEED_LOG.open("a", encoding="utf-8") as fh:
                fh.write(json.dumps(entry) + "\n")

    return out


def list_all_c1_files() -> list[Path]:
    """Return all c=1 checkpoint .txt files sorted with priority basins first + newest additions."""
    files = sorted(CHECKPOINTS_DIR.glob("c1_*.txt"))
    priority_prefixes = [
        "c1_n539_r2_900da21ada946a0a.txt",  # ONLY non-2x=z candidate!
        "c1_n539_r7_f22783954e29de5f.txt",  # 83.3% M=541 pal
        "c1_n539_r6_507bb352f77656e9.txt",  # 79.9% M=541 pal
        "c1_n540_r7_caf8d6c0c7f84d73.txt",  # N=540 c=1
        "c1_n541_r8_1ceff93f91877c97.txt",  # N=541 c=1
        "c1_n539_r3_2d9b240d283ac45d.txt",  # (37,37,74)
        "c1_n539_r4_a2d6e3502a5d9795.txt",  # (22,22,44)
        "c1_n539_r8_499976177f36e4aa.txt",  # (5,5,10)
        "c1_n539_r7_d9dc3137a59c72ff.txt",  # (2,2,4)
    ]
    by_name = {f.name: f for f in files}
    ordered: list[Path] = []
    seen: set[str] = set()
    for name in priority_prefixes:
        if name in by_name:
            ordered.append(by_name[name])
            seen.add(name)
    # Add newest Wave 4B discoveries right after top priority
    new_4b = sorted(
        [f for f in files if f.name not in seen and "_4b_" in f.name],
        key=lambda p: p.stat().st_mtime,
        reverse=True,
    )
    for f in new_4b:
        ordered.append(f)
        seen.add(f.name)
    for f in files:
        if f.name not in seen:
            ordered.append(f)
    return ordered
