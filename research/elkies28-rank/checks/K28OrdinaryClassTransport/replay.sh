#!/usr/bin/env bash
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
D2="$ROOT/.scratch/large-ramified-replay-v1/out"
SMALL="$ROOT/.scratch/small-localization-replay-v1/out"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
M=K28OrdinaryClassTransport
SRC="$HERE/src"; OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-ordinary-class-transport-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose a fresh REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs" "$HERE/verification/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}'); [ "$N" -eq 14 ] || exit 65
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
(cd "$HERE" && sha256sum -c SOURCE.sha256) || exit $?
(cd "$HERE" && sha256sum -c DEPENDENCIES.sha256) || exit $?
if rg --no-ignore -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$SRC"/*.lean; then exit 66; fi
{
 "$ELAN" run "$TC" lean --version
 printf 'BEGIN_UTC=%s\nCOMPONENT=K28OrdinaryClassTransport\nFRESH_MODULES=%s\n' "$(date -u +%FT%TZ)" "$M"
 printf 'GIT_HEAD=%s\n' "$(git -C "$ROOT" rev-parse HEAD)"
 printf 'Adopted caches named here are not represented as freshly rebuilt upstream.\n'
 printf 'CORE=%s\nD2=%s\nSMALL=%s\n' "$CORE" "$D2" "$SMALL"
 printf 'LEAN_PATH entries=%s\n%s\n' "$N" "$LP"
 sha256sum "$SRC/$M.lean" "$PIN/lean-toolchain" "$PIN/lake-manifest.json"
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
START=$SECONDS
if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$SMALL:$D2:$CORE:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/$M.olean" "$SRC/$M.lean" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/logs/$M.log" 2>&1; then RC=0; else RC=$?; fi
printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$M" "$RC" "$((SECONDS-START))" | tee -a "$OUT/status.tsv"
cat "$OUT/logs/$M.log"
[ "$RC" -eq 0 ] || exit "$RC"
python3 - "$OUT" 19 <<'PY'
from pathlib import Path
import re,json,sys
out=Path(sys.argv[1]); reports=[]
for f in sorted((out/'logs').glob('*.log')):
 for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",f.read_text()):
  ax=[] if m[3] is None else [x.strip() for x in m[3].split(',') if x.strip()]
  reports.append({'file':f.name,'name':m[1],'axioms':ax})
bad=[x for x in reports if not set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}]
assert len(reports)==int(sys.argv[2]),(len(reports),sys.argv[2])
assert not bad,bad
names={x['name'] for x in reports}
assert len(names)==len(reports),'duplicate or unexpected audit reports'
(out/'axioms.json').write_text(json.dumps({'count':len(reports),'unexpected':bad,'reports':reports},indent=2)+'\n')
print('AXIOMS_OK',len(reports),'standard-only reports')
PY
RC=$?; [ "$RC" -eq 0 ] || exit "$RC"
cp "$OUT/status.tsv" "$OUT/environment.txt" "$OUT/axioms.json" "$HERE/verification/"
cp "$OUT/logs/$M.log" "$HERE/verification/logs/$M.log"
printf 'END_UTC=%s\n' "$(date -u +%FT%TZ)" > "$HERE/verification/finished.txt"
(cd "$HERE" && { rg --files --no-ignore src verification; printf '%s\n' README.md VERIFICATION.md MEMBER_SCOPE.md SOURCE.sha256 DEPENDENCIES.sha256 replay.sh; } | sort | xargs sha256sum > Receipt.sha256)
printf 'REPLAY_OK: actual ordinary/normalized-factor presentation transport only; full generation and integral exactness remain open.\n'
