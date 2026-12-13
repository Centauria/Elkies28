#!/usr/bin/env bash
set -euo pipefail
ROOT="${1:?absolute repository root}"
OUT="${2:?new private output directory}"
# Use the repository-pinned interpreter declared by .python-version and uv.lock.
uv run --frozen --no-sync --directory "$ROOT" python -B \
  "$ROOT/research/elkies28-rank/checks/K28ActualSupportCount/replay.py" \
  --root "$ROOT" --lake "${LAKE:-lake}" --out "$OUT"
