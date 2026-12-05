#!/usr/bin/env bash
# Optional full fresh replay of the adopted external SOURCE_COMPLETE matrix certificate.
# It normally takes several hours: no invocation is hidden in ordinary component commits.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$ROOT/.scratch/raw-matrix-certificate-replay-v1"}
if [ -e "$OUT/logs/results.jsonl" ]; then
  printf 'REFUSED existing replay log directory %s; choose fresh REPLAY_OUT.\n' "$OUT" >&2
  exit 64
fi
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo 'requires exactly 14 pinned LEAN_PATH entries' >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'REFUSED non-pinned path' >&2; exit 65;; esac
export PINNED_LEAN_PATH="$LP"
export REPLAY_OUT="$OUT"
printf 'Full source replay requested at %s; source is the 1351-file adopted Lean tree, not Windows oleans.\n' "$(date -u +%FT%TZ)" | tee "$OUT-input.txt"
python3 "$HERE/replay.py" | tee "$OUT-full.log"
