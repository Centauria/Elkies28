#!/usr/bin/env bash
set -u -o pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-raw-segment-25-to-64-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose a new REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
( cd "$HERE" && sha256sum -c SOURCE.sha256 )
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}'); [ "$N" -eq 14 ] || exit 65
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
"$ELAN" run "$TC" lean --version
if rg --no-ignore -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$HERE/src"/*.lean; then exit 66; fi
{
 printf 'BEGIN_UTC=%s\nFRESH copied 25To64 dependency closure, 28 modules; adopted fixed-67 core only: %s\n' "$(date -u +%FT%TZ)" "$CORE"
 printf 'Original input is member abandoned; this coordinator replay produced the acceptance judgment. No member final report is relied upon.\n'
 printf 'LEAN_PATH entries=%s\n%s\n' "$N" "$LP"
 sha256sum "$HERE/src"/*.lean "$CORE/K28PrimeThree.olean"
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
while read -r M; do
 rm -f "$OUT/out/$M.olean"
 START=$SECONDS
 if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$CORE:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/$M.olean" "$HERE/src/$M.lean" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/logs/$M.log" 2>&1; then RC=0; else RC=$?; fi
 printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$M" "$RC" "$((SECONDS-START))" | tee -a "$OUT/status.tsv"
 cat "$OUT/logs/$M.log"
 [ "$RC" -eq 0 ] || exit "$RC"
done < "$HERE/modules.txt"
python3 - "$HERE" "$OUT" <<'PY'
from pathlib import Path
import re,json,sys
here,out=map(Path,sys.argv[1:])
expected=json.loads((here/'report-counts.json').read_text())
reports=[]
for f in sorted((out/'logs').glob('*.log')):
 found=[]
 for q in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",f.read_text()):
  ax=[] if q[3] is None else [x.strip() for x in q[3].split(',')]
  found.append({'file':f.name,'name':q[1],'axioms':ax})
 assert len(found)==expected[f.stem],(f.name,len(found),expected[f.stem])
 bad=[x for x in found if not set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}]
 assert not bad,(f.name,bad)
 reports.extend(found)
print('ALL_28_MODULES_FRESH_AND_AXIOMS_OK',len(reports))
(out/'axioms.json').write_text(json.dumps({'count':len(reports),'unexpected':[],'reports':reports},indent=2)+'\n')
status=(out/'status.tsv').read_text().splitlines();assert len(status)==28 and all(x.split('\t')[2]=='0' for x in status)
(out/'artifacts.sha256').write_text(''.join(__import__('hashlib').sha256(p.read_bytes()).hexdigest()+'  '+str(p)+'\n' for p in sorted((out/'out').glob('*.olean'))))
PY
printf 'END_UTC=%s\n' "$(date -u +%FT%TZ)" > "$OUT/finished.txt"
# Normalize only trailing whitespace in diagnostic log lines; never edit proofs.
python3 - "$OUT/logs" <<'PY'
from pathlib import Path
import sys
for p in Path(sys.argv[1]).glob('*.log'):
    p.write_text('\n'.join(x.rstrip() for x in p.read_text().splitlines())+'\n')
PY
cp "$OUT/status.tsv" "$OUT/environment.txt" "$OUT/axioms.json" "$OUT/artifacts.sha256" "$OUT/finished.txt" "$HERE/verification/"
cp "$OUT/logs"/*.log "$HERE/verification/logs/"
( cd "$HERE" && sha256sum replay.sh README.md VERIFICATION.md modules.txt report-counts.json source-data-audit.txt SOURCE.sha256 > Receipt.sources.sha256 )
( cd "$HERE" && cat Receipt.sources.sha256 && rg --files verification | sort | xargs sha256sum >> Receipt.sources.sha256 && mv Receipt.sources.sha256 Receipt.sha256 )

printf 'M3_COORDINATOR_BOUNDED_REPLAY_OK: genuine raw factor-base columns25--64 only; no full presentation, generation or hg claim.\n'
