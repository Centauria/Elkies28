#!/usr/bin/env bash
set -u -o pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
R=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
cd "$HERE" || exit $?
PIN="$R/.scratch/dk-sw-layer-36/source"
CORE="$R/.scratch/review-real-sign-fixed-v2/olean"
REL="$R/.scratch/k28-relation-producers-replay-v1/out"
FULL="$R/.scratch/review-elkies28-final/own-replay/olean"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$R/.scratch/k28-ordinary-presentation-replay-v1"}
if [ -e "$OUT/status.tsv" ] && [ "${RESUME:-0}" != 1 ]; then echo 'choose a fresh REPLAY_OUT or explicit RESUME=1' >&2; exit 64; fi
mkdir -p "$OUT/oleans" "$OUT/logs"
if [ ! -e "$OUT/status.tsv" ]; then : > "$OUT/status.tsv"; fi
( cd "$HERE" && sha256sum -c SOURCE.sha256 ) || exit 65
( cd "$HERE" && sha256sum -c DEPENDENCIES.sha256 ) || exit 65
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit 70
N=$(printf '%s' "$LP" | awk -F: '{print NF}'); [ "$N" -eq 14 ] || exit 71
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 72;; esac
"$ELAN" run "$TC" lean --version > "$OUT/toolchain.txt" || exit 73
COUNT=0
compile () {
 local MODULE="$1" SOURCE="$2"
 local DEST="$OUT/oleans/$MODULE.olean" LOG="$OUT/logs/${MODULE//\//_}.log"
 mkdir -p "$(dirname "$DEST")"
 if [ -f "$DEST" ] && awk -F '\t' -v m="$MODULE" '$2==m && $3==0 {found=1} END{exit found?0:1}' "$OUT/status.tsv"; then
   COUNT=$((COUNT+1)); echo "RESUME_OK $MODULE"; return
 fi
 local START SEC0 RC
 START=$(date -u +%FT%TZ); SEC0=$SECONDS
 set +e
 ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/oleans:$REL:$CORE:$FULL:$LP" \
   "$ELAN" run "$TC" lean -j1 --tstack=400000 -R "$HERE" \
   -o "$DEST" "$SOURCE" ) 9>"$R/.scratch/dk-sw-layer-36/compile.lock" > "$LOG" 2>&1
 RC=$?; set -e
 printf '%s\t%s\t%s\t%s\n' "$START" "$MODULE" "$RC" "$((SECONDS-SEC0))" | tee -a "$OUT/status.tsv"
 COUNT=$((COUNT+1))
 if [ "$RC" -ne 0 ]; then cat "$LOG"; exit "$RC"; fi
}
compile PrattCompact src/PrattCompact.lean
for K in $(seq 0 66); do M=$(printf 'K28P%03d' "$K"); compile "pratt/$M" "src/pratt/$M.lean"; done
for M in K28GlobalPrime K28RootDatum K28GeneralKummer K28Column; do compile "$M" "src/$M.lean"; done
for KIND in R Q Z; do
 LAST=45; [ "$KIND" = R ] && LAST=86; [ "$KIND" = Q ] && LAST=74
 for K in $(seq 0 "$LAST"); do M=$(printf 'K28%s%03d' "$KIND" "$K"); compile "roots/$M" "src/compactroots/$M.lean"; done
done
compile K28Special src/K28Special.lean
for K in $(seq 0 464); do M=$(printf 'K28C%03d' "$K"); compile "raw/$M" "src/raw/$M.lean"; done
for K in $(seq 0 58); do M=$(printf 'K28T00N%03d' "$K"); compile "combinetree/$M" "src/combinetree/$M.lean"; done
for K in $(seq 0 7); do M=$(printf 'K28T01N%03d' "$K"); compile "combinetree/$M" "src/combinetree/$M.lean"; done
compile combinetree/K28T02N000 src/combinetree/K28T02N000.lean
compile K28OrdinaryPresentation src/K28OrdinaryPresentation.lean
compile K28OrdinaryAudit src/K28OrdinaryAudit.lean
[ "$COUNT" -eq 816 ] || { echo "wrong module count $COUNT" >&2; exit 74; }
printf 'END_UTC=%s
' "$(date -u +%FT%TZ)" > "$OUT/finished.txt"
