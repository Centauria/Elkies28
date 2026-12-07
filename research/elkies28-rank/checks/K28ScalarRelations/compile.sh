#!/usr/bin/env bash
# Coordinator's scoped replay driver for the accepted aggregate.
# Invoke from any directory: bash research/elkies28-rank/checks/K28ScalarRelations/compile.sh K28ScalarAllIntervals
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel)
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
M=${1:-K28ScalarAllIntervals}
case "$M" in ScalarGroups/G15|ScalarShards/G150|K28ScalarAllIntervals) ;; *) printf 'Only accepted target modules are replayed by this driver\n' >&2; exit 64;; esac
ORD="$ROOT/.scratch/elkies28-smxb9nm13-m4-review/fresh-v3/oleans"
PRIN="$ROOT/.scratch/k28-principal-relations-canonical-v1/out"
FULL="$ROOT/.scratch/review-elkies28-final/own-replay/olean"
RET="$ROOT/.scratch/k28-retained-columns-replay-v2/out"
KRIT="$ROOT/.scratch/elkies28-smxb9nm13-m8-review/independent-verification/out"
REL="$ROOT/.scratch/k28-relation-producers-replay-v1/out"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
MAX="$ROOT/.scratch/k28-maximal-order-replay-v1/out"
GROUPED="$ROOT/.ultramath/smxbzai3k/m4/out"
M6="$ROOT/.ultramath/smxbzai3k/m6/out"
DY="$ROOT/.scratch/elkies28-canonical-accepted-v1/K28SmallDyadicFibre/out"
LR="$ROOT/.scratch/large-ramified-replay-v1/out"
SEV="$ROOT/.scratch/elkies28-canonical-accepted-v1/K28SeventeenTransport/out"
SMALL="$ROOT/.scratch/small-localization-replay-v1/out"
for D in "$ORD" "$PRIN" "$FULL" "$RET" "$KRIT" "$REL" "$CORE" "$MAX" "$GROUPED" "$M6" "$DY" "$LR" "$SEV" "$SMALL"; do test -d "$D"; done
test -s "$HERE/deps/adopted/ScalarShards/G150.olean"
test -s "$HERE/out/ScalarGroups/G15.olean" || test "$M" = ScalarGroups/G15
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { printf 'wrong LEAN_PATH entries=%s\n' "$N" >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
BASE="$HERE/out:$HERE/deps/adopted:$GROUPED:$M6:$DY:$LR:$SEV:$SMALL:$MAX:$ORD:$PRIN:$FULL:$RET:$KRIT:$REL:$CORE:$LP"
mkdir -p "$HERE/out/$(dirname "$M")" "$HERE/logs/$(dirname "$M")"
rm -f "$HERE/out/$M.olean" "$HERE/out/$M.olean.private"
START=$(date -u +%FT%TZ)
(flock 9; env -u LEAN_PATH LEAN_PATH="$BASE" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$HERE/out/$M.olean" "$HERE/src/$M.lean") 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" >"$HERE/logs/$M.log" 2>&1
RC=$?
printf 'BEGIN_UTC=%s\nEND_UTC=%s\nMODULE=%s\nEXIT=%s\nSOURCE_SHA256=%s\nARTIFACT_SHA256=%s\n' "$START" "$(date -u +%FT%TZ)" "$M" "$RC" "$(sha256sum "$HERE/src/$M.lean" | awk '{print $1}')" "$(sha256sum "$HERE/out/$M.olean" | awk '{print $1}')" > "$HERE/logs/$M.status"
cat "$HERE/logs/$M.log"
printf 'RAW_EXIT=%s\n' "$RC"
exit "$RC"
