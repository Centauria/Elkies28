#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../../../.." && pwd)
cd "$ROOT"
PYTHON="${PYTHON:-$ROOT/.venv/Scripts/python.exe}"
"$PYTHON"  research/elkies28-rank/checks/K28CompactColumnIncidence/replay.py
LEAN_MEMORY_LIMIT=6144 LEAN_NUM_THREADS=1 lake env lean -j1 proof/K28CompactColumnIncidence.lean
LEAN_MEMORY_LIMIT=6144 LEAN_NUM_THREADS=1 lake env lean -j1 research/elkies28-rank/checks/K28CompactColumnIncidence/SmallTests.lean
