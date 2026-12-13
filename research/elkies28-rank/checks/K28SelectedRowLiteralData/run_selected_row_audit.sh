#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/../../../.." && pwd)"
cd "$root"
LAKE="${LAKE:-lake}"
export PATH="$(dirname "$LAKE"):$PATH"
TIME="${TIME:-/usr/bin/time}"
command -v "$TIME" >/dev/null || TIME="time"
PYTHON="${PYTHON:-python3.12}"
"$PYTHON" -B research/elkies28-rank/checks/K28SelectedRowLiteralData/GenerateSelectedRowData.py
"$PYTHON" -B research/elkies28-rank/checks/K28SelectedRowLiteralData/VerifySourceLiteral.py
"$TIME" -f '\nWALL=%e CPU_USER=%U CPU_SYS=%S MAX_RSS_KB=%M' \
  "$LAKE" env lean proof/K28SelectedRowLiteralData.lean
"$LAKE" env lean research/elkies28-rank/checks/K28SelectedRowLiteralData/TagBoundaryProbe.lean
"$LAKE" env lean research/elkies28-rank/checks/K28SelectedRowLiteralData/KernelNegative.lean
printf '\nSelected-row replay and Lean process completed; no determinant certificate asserted.\n'
