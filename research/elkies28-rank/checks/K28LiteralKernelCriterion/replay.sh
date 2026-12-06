#!/usr/bin/env bash
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-literal-kernel-criterion-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose a new REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out/FullData" "$OUT/logs/deps" "$HERE/verification/final/logs/deps"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo 'pinned LEAN_PATH does not have 14 entries' >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'forbidden /opt Lean layer' >&2; exit 65;; esac
case ":$LP:" in *dedekind_zeta/vendor/class-field-theory*) :;; *) echo 'missing vendored class-field theory' >&2; exit 65;; esac
(cd "$HERE" && sha256sum -c SOURCE.sha256) > "$OUT/hash-check.log" 2>&1 || { cat "$OUT/hash-check.log"; exit 66; }
if rg --no-ignore -n --glob '*.lean' '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$HERE/src" "$HERE/deps"; then
  echo 'forbidden declaration or proof escape in sources' >&2
  exit 66
fi
{
  "$ELAN" run "$TC" lean --version
  printf 'EXPECTED_LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9\n'
  printf 'BEGIN_UTC=%s\n' "$(date -u +%FT%TZ)"
  printf 'FRESH_ELKIES_MODULES=11; no Elkies-specific olean caches adopted\n'
  printf 'ADOPTED_LAYER=pinned source lake environment only\n'
  printf 'LEAN_PATH_ENTRIES=%s\n%s\n' "$N" "$LP"
  printf 'COMMIT=%s\n' "$(git -C "$ROOT" rev-parse HEAD)"
  printf 'BRANCH=%s\n' "$(git -C "$ROOT" branch --show-current)"
  sha256sum "$HERE"/src/*.lean "$HERE"/deps/*.lean "$HERE"/deps/FullData/*.lean "$HERE/replay.sh"
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
for M in PackedCSR RankCert2 RankTransport FlatLead FullData.Payload FullData.Projection FullData.ProjectionChecks FullData.Matrix K28Cubic; do
  SRC="$HERE/deps/${M//./\/}.lean"
  OBJ="$OUT/out/${M//./\/}.olean"
  LOG="$OUT/logs/deps/$M.log"
  START=$(date -u +%FT%TZ); T=$SECONDS
  if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OBJ" "$SRC" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" >"$LOG" 2>&1; then RC=0; else RC=$?; fi
  printf '%s\t%s\t%s\t%s\t%s\n' "$START" "$(date -u +%FT%TZ)" "$M" "$RC" "$((SECONDS-T))" >> "$OUT/status.tsv"
  if [ "$RC" -ne 0 ]; then cat "$OUT/status.tsv"; tail -100 "$LOG"; exit "$RC"; fi
done
for M in K28IntegralKernelObstruction K28LiteralRowKernelCriterion; do
  SRC="$HERE/src/$M.lean"
  OBJ="$OUT/out/$M.olean"
  LOG="$OUT/logs/$M.log"
  START=$(date -u +%FT%TZ); T=$SECONDS
  if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OBJ" "$SRC" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" >"$LOG" 2>&1; then RC=0; else RC=$?; fi
  printf '%s\t%s\t%s\t%s\t%s\n' "$START" "$(date -u +%FT%TZ)" "$M" "$RC" "$((SECONDS-T))" >> "$OUT/status.tsv"
  if [ "$RC" -ne 0 ]; then cat "$OUT/status.tsv"; tail -100 "$LOG"; exit "$RC"; fi
done
python3 - "$OUT" <<'PY'
from pathlib import Path
import json,re,sys
out=Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
reports=[]
for f in sorted((out/'logs').rglob('*.log')):
    text=f.read_text()
    for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text):
        ax=[] if m[3] is None else [x.strip() for x in m[3].replace('\n',' ').split(',') if x.strip()]
        reports.append({'log':str(f.relative_to(out)),'declaration':m[1],'axioms':ax})
bad=[r for r in reports if not set(r['axioms'])<=allowed]
assert not bad,bad
principal=[r for r in reports if r['log'].startswith('logs/K28')]
assert len(principal)==9,len(principal)
status=(out/'status.tsv').read_text().splitlines()
assert len(status)==11,len(status)
assert all(line.split('\t')[3]=='0' for line in status),status
(out/'axioms.json').write_text(json.dumps({'all_reports':len(reports),'principal_reports':len(principal),'unexpected':bad,'reports':reports},indent=2)+'\n')
print(f'AXIOMS_OK all={len(reports)} principal={len(principal)} standard-only')
PY
RC=$?
[ "$RC" -eq 0 ] || exit "$RC"
printf 'END_UTC=%s\n' "$(date -u +%FT%TZ)" > "$OUT/finished.txt"
cp "$OUT/status.tsv" "$OUT/environment.txt" "$OUT/axioms.json" "$OUT/finished.txt" "$OUT/hash-check.log" "$HERE/verification/final/"
cp "$OUT/logs"/*.log "$HERE/verification/final/logs/"
cp "$OUT/logs/deps"/*.log "$HERE/verification/final/logs/deps/"
( cd "$HERE" && { rg --files --no-ignore src deps verification; printf '%s\n' README.md RESULT.md SOURCE.sha256 replay.sh; } | sort | xargs sha256sum > Receipt.sha256 )
printf 'REPLAY_OK: 11 fresh modules; literal-row criterion and F2 non-inference countermodels only; no K28 generation/exactness claim.\n'
