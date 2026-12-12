#!/usr/bin/env bash
# Equivalent Unix launcher with environment-level input/output paths.
# The verified Windows single entry is replay.py; this script uses no untracked runtime assumptions.
set -euo pipefail
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../../../../.." && pwd)
PYTHON=${PYTHON:-python3.12}
GP=${GP:?native PARI/GP 2.18.1 binary required}
OUT=${OUT:?fresh absolute output directory required}
"$PYTHON" -B "$ROOT/research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitCertificate/replay.py" --gp "$GP" --output "$OUT"
