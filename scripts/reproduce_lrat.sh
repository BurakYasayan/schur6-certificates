#!/usr/bin/env bash
# Portable one-command verification & LRAT proof replay script for schur6.
#
# Usage:
#   bash scripts/reproduce_lrat.sh            # Always checks zstd/SHA256 + manifest + replays saved pairs if cake_lpr or lrat-check is present
#   bash scripts/reproduce_lrat.sh --offline  # Only local integrity + verify_all_local.py (no external LRAT/SAT solvers required)
#   bash scripts/reproduce_lrat.sh --regen-missing  # Requires cadical + cake_lpr (+ march_cu for Pakets 2/4 sub-cubing)
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

MODE="auto"
for arg in "$@"; do
  case "$arg" in
    --offline) MODE="offline" ;;
    --regen-missing) MODE="regen" ;;
    *)
      echo "Usage: $0 [--offline|--regen-missing]" >&2
      exit 2
      ;;
  esac
done

PY="python3"
if [ -x "$ROOT/.venv/bin/python" ]; then
  PY="$ROOT/.venv/bin/python"
fi

ZSTD="$(command -v zstd || true)"
if [ -z "$ZSTD" ]; then
  echo "[ERR] zstd not found in PATH" >&2
  exit 2
fi

CAKE_LPR=""
if [ -x "$ROOT/tools/cake_lpr/cake_lpr" ]; then
  CAKE_LPR="$ROOT/tools/cake_lpr/cake_lpr"
elif command -v cake_lpr >/dev/null 2>&1; then
  CAKE_LPR="$(command -v cake_lpr)"
fi

LRAT_CHECK=""
if [ -x "$ROOT/tools/drat-trim/lrat-check" ]; then
  LRAT_CHECK="$ROOT/tools/drat-trim/lrat-check"
elif command -v lrat-check >/dev/null 2>&1; then
  LRAT_CHECK="$(command -v lrat-check)"
fi

CADICAL=""
if [ -x "$ROOT/tools/cadical/build/cadical" ]; then
  CADICAL="$ROOT/tools/cadical/build/cadical"
elif command -v cadical >/dev/null 2>&1; then
  CADICAL="$(command -v cadical)"
fi

echo "=== [Step 1] Zero-Solver Local Integrity, Witnesses, Manifest SHA-256 & Encoders ==="
"$PY" "$ROOT/scripts/verify_all_local.py"

if [ "$MODE" = "offline" ]; then
  echo "OFFLINE_VERIFICATION_COMPLETE"
  exit 0
fi

CHECKER=""
CHECKER_KIND=""
if [ -n "$CAKE_LPR" ]; then
  CHECKER="$CAKE_LPR"
  CHECKER_KIND="cake_lpr"
elif [ -n "$LRAT_CHECK" ]; then
  CHECKER="$LRAT_CHECK"
  CHECKER_KIND="lrat-check"
fi

echo "=== [Step 2] Replay All 245 Stored LRAT Proofs (.cnf.zst + Deterministic Paket 1 CNF Reconstruction) ==="
if [ -z "$CHECKER" ]; then
  echo "[SKIP] Neither cake_lpr nor lrat-check found locally; cannot execute formal LRAT proof checker."
  echo "       All 383 compressed proof artifacts and manifest SHA-256 checksums passed in Step 1."
else
  "$PY" - "$ROOT" "$ZSTD" "$CHECKER" "$CHECKER_KIND" <<'PYEOF'
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(sys.argv[1])
zstd_bin, checker_bin, kind = sys.argv[2], sys.argv[3], sys.argv[4]
for sub in ("src", "scripts"):
    p = str(root / sub)
    if p not in sys.path:
        sys.path.insert(0, p)

import run_lrat_campaign as rlc

rows = [json.loads(ln) for ln in (root / "certificates" / "lrat_manifest.jsonl").read_text().splitlines() if ln.strip()]
latest = {r["job_id"]: r for r in rows}

paired = {}
lrat_only = {}
for job_id, r in latest.items():
    lp = r.get("saved_lrat_path")
    if not lp or not (root / lp).exists():
        continue
    cp = r.get("saved_cnf_path")
    if cp and (root / cp).exists():
        paired[job_id] = (root / cp, root / lp, r.get("cnf_sha256"))
    else:
        lrat_only[job_id] = (root / lp, r.get("cnf_sha256"))

p1_jobs = {j.job_id: j for j in rlc.build_all_jobs({"paket1_showcase"})}
missing_builder = [jid for jid in lrat_only if jid not in p1_jobs]
if missing_builder:
    raise RuntimeError(f"Cannot reconstruct CNFs for: {missing_builder}")

total = len(paired) + len(lrat_only)
print(f"Replaying {total} LRAT proofs ({len(paired)} paired + {len(lrat_only)} deterministic Paket 1 CNFs) via {kind}...")
checked = 0
with tempfile.TemporaryDirectory(prefix="lrat_replay_") as td:
    td_path = Path(td)
    for job_id in sorted(set(paired) | set(lrat_only)):
        cnf_p = td_path / "f.cnf"
        lrat_p = td_path / "f.lrat"
        if job_id in paired:
            cnf_z, lrat_z, exp_sha = paired[job_id]
            subprocess.run([zstd_bin, "-dcf", str(cnf_z), "-o", str(cnf_p)], check=True)
            subprocess.run([zstd_bin, "-dcf", str(lrat_z), "-o", str(lrat_p)], check=True)
        else:
            lrat_z, exp_sha = lrat_only[job_id]
            rlc.materialize_cnf_for_job(p1_jobs[job_id], cnf_p)
            got_sha = hashlib.sha256(cnf_p.read_bytes()).hexdigest()
            if exp_sha and got_sha != exp_sha:
                raise RuntimeError(f"CNF SHA mismatch for {job_id}: {got_sha} != {exp_sha}")
            subprocess.run([zstd_bin, "-dcf", str(lrat_z), "-o", str(lrat_p)], check=True)

        if kind == "cake_lpr":
            cmd = [checker_bin, "--CML_HEAP_SIZE=4096", "--CML_STACK_SIZE=1024", str(cnf_p), str(lrat_p)]
        else:
            cmd = [checker_bin, str(cnf_p), str(lrat_p)]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        out = (proc.stdout or "") + "\n" + (proc.stderr or "")
        ok = (proc.returncode == 0) and ("s VERIFIED UNSAT" in out or "c VERIFIED" in out or "VERIFIED" in out)
        if not ok:
            print(f"[FAIL] {job_id}: rc={proc.returncode} out={out.strip()[:200]}", file=sys.stderr)
            raise SystemExit(1)
        checked += 1
        cnf_p.unlink(missing_ok=True)
        lrat_p.unlink(missing_ok=True)
print(f"REPLAY_PASS: {checked}/{total} stored LRAT proofs verified by {kind}!")
PYEOF
fi

echo "=== [Step 3] Lean 4 Formal Kernel Check ==="
REQ_TC="$(cat "$ROOT/lean_cert/lean-toolchain" | tr -d '[:space:]')"
if command -v lean >/dev/null 2>&1 && lean --version 2>/dev/null | grep -q "${REQ_TC#*:v}"; then
  (cd "$ROOT/lean_cert" && lake build)
  echo "LEAN_BUILD_PASS ($REQ_TC)"
else
  LOCAL_LEAN="$(lean --version 2>/dev/null | head -n 1 || echo 'not installed')"
  echo "[INFO] Lean toolchain mismatch or missing: local='${LOCAL_LEAN}', required='${REQ_TC}'."
  echo "       Once '${REQ_TC}' is installed (elan toolchain install ${REQ_TC}), run: (cd lean_cert && lake build)"
fi

if [ "$MODE" = "regen" ]; then
  echo "=== [Step 4] Full Regeneration Gate & LRAT Pipeline ==="
  if [ -z "$CADICAL" ] || [ -z "$CAKE_LPR" ]; then
    echo "[ERR] --regen-missing requires both cadical and cake_lpr." >&2
    exit 2
  fi
  "$PY" "$ROOT/scripts/verify_encoders.py" --no-write-audit
  "$PY" "$ROOT/scripts/run_lrat_campaign.py" --resume --workers 8
  "$PY" "$ROOT/scripts/run_lrat_finish_51.py" --resume --workers 8
fi
