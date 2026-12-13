#!/usr/bin/env bash
set -euo pipefail
ROOT="${1:?absolute repository root}"
PRIMITIVE="${2:?primitive-bezout.txt certificate}"
OUT="${3:?fresh private output directory}"
uv run --frozen --no-sync --directory "$ROOT" python -B \
  "$ROOT/research/elkies28-rank/checks/K28GlobalIndex/LiteralAllColumns/verify.py" \
  --root "$ROOT" --primitive-bezout "$PRIMITIVE" --out "$OUT"
