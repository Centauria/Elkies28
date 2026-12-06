#!/usr/bin/env bash
set -u -o pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
SEG="$ROOT/.scratch/k28-raw-segment-25-to-64-replay-v1/out"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-raw-root92928-replay-v1"}
START_LINE=${1:-1}; END_LINE=${2:-377}
if [ "${RESUME:-0}" = 1 ]; then
  mkdir -p "$OUT/out" "$OUT/logs"
else
  [ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose a new REPLAY_OUT or explicit RESUME=1' >&2; exit 64; }
  mkdir -p "$OUT/out" "$OUT/logs"
fi
( cd "$HERE" && sha256sum -c SOURCE.sha256 ) || exit $?
( cd "$HERE" && PYTHONPATH=tools python3 tools/generate_raw_assembly.py \
  "$ROOT/research/elkies28-rank/checks/FullMatrix/data/Columns.txt" --out src --check ) || exit $?
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}'); [ "$N" -eq 14 ] || exit 65
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
"$ELAN" run "$TC" lean --version > "$OUT/lean-version.txt"
{
  printf 'UTC=%s\nPINNED_PATH_ENTRIES=%s\n%s\n' "$(date -u +%FT%TZ)" "$N" "$LP"
  printf 'ADOPTED_RAW_ROOT_DEPENDENCIES (not newly proved here):\n%s\n%s\n' "$CORE/K28PrimeThree.olean" "$SEG/K28RawSegmentCommon.olean"
  cat "$ROOT/.scratch/dk-sw-layer-36/source-revision.txt"
  git -C "$ROOT" log -1 --format='HEAD=%H'
} > "$OUT/environment.txt"
: > "$OUT/status.lock"
CURRENT=0
while read -r M; do
  CURRENT=$((CURRENT+1))
  [ "$CURRENT" -ge "$START_LINE" ] && [ "$CURRENT" -le "$END_LINE" ] || continue
  O="$OUT/out/${M//./\/}.olean"
  mkdir -p "$(dirname "$O")"
  if [ "${RESUME:-0}" = 1 ] && [ -f "$O" ] && \
      awk -F '\t' -v m="$M" '$2==m && $3==0 {ok=1} END{exit !ok}' "$OUT/status.tsv"; then
    continue
  fi
  case "$M" in
    K28CompactRoot|RawRootAll|RawRootAudit) F="$HERE/src/$M.lean";;
    RawRoot.C*|RawRoot.G*) F="$HERE/src/${M//./\/}.lean";;
    *) echo "bad module $M" >&2; exit 66;;
  esac
  rm -f "$O"
  START=$SECONDS
  compile_one() {
    if [ "${FLOCK_HELD:-0}" = 1 ]; then
      env -u LEAN_PATH LEAN_PATH="$OUT/out:$SEG:$CORE:$LP" \
        "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$O" "$F"
    else
      ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$SEG:$CORE:$LP" \
        "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$O" "$F" ) \
        9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock"
    fi
  }
  if compile_one >"$OUT/logs/$M.log" 2>&1; then RC=0; else RC=$?; fi
  printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$M" "$RC" "$((SECONDS-START))" | tee -a "$OUT/status.tsv"
  [ "$RC" -eq 0 ] || { cat "$OUT/logs/$M.log"; exit "$RC"; }
done < "$HERE/modules.txt"
