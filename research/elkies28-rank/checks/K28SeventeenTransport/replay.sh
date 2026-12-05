#!/usr/bin/env bash
set -u -o pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
SMALL="$ROOT/.scratch/small-localization-replay-v1/out"
LARGE="$ROOT/.scratch/large-ramified-replay-v1/out"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
SRC="$HERE/src"; OUT=${REPLAY_OUT:-"$ROOT/.scratch/elkies28-k28seventeentransport-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose a new REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}'); [ "$N" -eq 14 ] || exit 65
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
( cd "$HERE" && sha256sum -c SOURCE.sha256 )
if rg --no-ignore -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$SRC"/*.lean; then exit 66; fi
{
 "$ELAN" run "$TC" lean --version
 printf 'BEGIN_UTC=%s\nCOMPONENT=K28SeventeenTransport\nFRESH_MODULES=LocalizedClassInterface IntermediateFibres K28SeventeenTransport\n' "$(date -u +%FT%TZ)"
 printf 'Adopted caches named in this script, not freshly rebuilt upstream.\n'
 printf 'LEAN_PATH entries=%s\n%s\n' "$N" "$LP"
 sha256sum "$SRC"/*.lean
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
for M in LocalizedClassInterface IntermediateFibres K28SeventeenTransport; do
 START=$SECONDS
 if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$SMALL:$LARGE:$CORE:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/$M.olean" "$SRC/$M.lean" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/logs/$M.log" 2>&1; then RC=0; else RC=$?; fi
 printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$M" "$RC" "$((SECONDS-START))" | tee -a "$OUT/status.tsv"
 cat "$OUT/logs/$M.log"; [ "$RC" -eq 0 ] || exit "$RC"
done
python3 - "$OUT" 27 <<'PY'
from pathlib import Path
import re,json,sys
out=Path(sys.argv[1]); reports=[]
for f in sorted((out/'logs').glob('*.log')):
 for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",f.read_text()):
  ax=[] if m[3] is None else [x.strip() for x in m[3].split(',')]
  reports.append({'file':f.name,'name':m[1],'axioms':ax})
bad=[x for x in reports if not set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}]
assert len(reports)==int(sys.argv[2]),(len(reports),sys.argv[2])
assert not bad,bad
(out/'axioms.json').write_text(json.dumps({'count':len(reports),'unexpected':bad,'reports':reports},indent=2)+'\n')
print('AXIOMS_OK',len(reports),'standard-only reports')
PY
cp "$OUT/status.tsv" "$OUT/environment.txt" "$OUT/axioms.json" "$HERE/verification/"
cp "$OUT/logs"/*.log "$HERE/verification/logs/"
printf 'END_UTC=%s\n' "$(date -u +%FT%TZ)" > "$HERE/verification/finished.txt"
( cd "$HERE" && rg --files README.md VERIFICATION.md SOURCE.sha256 replay.sh verification | sort | xargs sha256sum > Receipt.sha256 )
printf 'REPLAY_OK: K28SeventeenTransport, bounded component only; original rank target remains open.\n'
