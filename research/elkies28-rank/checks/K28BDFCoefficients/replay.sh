#!/usr/bin/env bash
set -u -o pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
PP="$ROOT/.scratch/elkies28-canonical-accepted-v1/K28BDFPrimePower/out"
MAX="$ROOT/.scratch/k28-maximal-order-replay-v1/out"
QUAD="$ROOT/.scratch/quadratic-bdf-replay-v1/out"
BDF="$ROOT/.scratch/bdf-localization-replay-v2/out"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-bdf-coefficients-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing replay status; choose fresh REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo "expected 14 LEAN_PATH entries, got $N" >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'non-pinned toolchain path' >&2; exit 65;; esac
(cd "$HERE" && sha256sum -c SOURCE.sha256 && sha256sum -c DEPENDENCY_OLEANS.sha256) || exit $?
if rg --no-ignore -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$HERE/src"/*.lean; then
  echo 'forbidden source construct' >&2; exit 66
fi
{
  "$ELAN" run "$TC" lean --version
  printf 'BEGIN_UTC=%s\nCOMPONENT=K28BDFConstantCertificate+K28BDFPrimeCoefficient\n' "$(date -u +%FT%TZ)"
  printf 'FRESH_MODULES=TotalRealK28 K28BDFConstantCertificate K28BDFPrimeCoefficient K28BDFFactorCoefficient K28BDFAudit\n'
  printf 'ADOPTED_TOTAL_REAL_SOURCE=adopted/TotalRealK28.lean (byte-identical canonical source; freshly compiled here)\n'
  printf 'ADOPTED_CACHES_NOT_FRESH=%s\n%s\n%s\n%s\n%s\n' "$PP" "$MAX" "$QUAD" "$BDF" "$CORE"
  printf 'LEAN_PATH entries=%s\n%s\n' "$N" "$LP"
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
compile_one() {
  local module=$1 source=$2 start rc
  start=$SECONDS
  if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$PP:$MAX:$QUAD:$BDF:$CORE:$LP" \
      "$ELAN" run "$TC" lean -j1 --tstack=400000 \
      -o "$OUT/out/$module.olean" "$source" ) \
      9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
      > "$OUT/logs/$module.log" 2>&1; then rc=0; else rc=$?; fi
  printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$module" "$rc" "$((SECONDS-start))" | tee -a "$OUT/status.tsv"
  cat "$OUT/logs/$module.log"
  return "$rc"
}
compile_one TotalRealK28 "$HERE/adopted/TotalRealK28.lean" || exit $?
compile_one K28BDFConstantCertificate "$HERE/src/K28BDFConstantCertificate.lean" || exit $?
compile_one K28BDFPrimeCoefficient "$HERE/src/K28BDFPrimeCoefficient.lean" || exit $?
compile_one K28BDFFactorCoefficient "$HERE/src/K28BDFFactorCoefficient.lean" || exit $?
compile_one K28BDFAudit "$HERE/src/K28BDFAudit.lean" || exit $?
python3 - "$OUT" 32 <<'PY'
from pathlib import Path
import json,re,sys
out=Path(sys.argv[1]); reports=[]
for f in sorted((out/'logs').glob('*.log')):
 for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",f.read_text(),re.S):
  ax=[] if m[3] is None else [x.strip() for x in m[3].replace('\n',' ').split(',')]
  reports.append({'file':f.name,'name':m[1],'axioms':ax})
bad=[x for x in reports if not set(x['axioms']) <= {'propext','Classical.choice','Quot.sound'}]
assert len(reports)==int(sys.argv[2]),(len(reports),sys.argv[2])
assert not bad,bad
(out/'axioms.json').write_text(json.dumps({'count':len(reports),'unexpected':bad,'reports':reports},indent=2)+'\n')
print('AXIOMS_OK',len(reports),'standard-only reports')
PY
rc=$?
[ "$rc" -eq 0 ] || exit "$rc"
printf 'END_UTC=%s\n' "$(date -u +%FT%TZ)" >> "$OUT/environment.txt"
mkdir -p "$HERE/verification/logs"
cp "$OUT/status.tsv" "$OUT/environment.txt" "$OUT/axioms.json" "$HERE/verification/"
cp "$OUT/logs"/*.log "$HERE/verification/logs/"
( cd "$HERE" && sha256sum replay.sh SOURCE.sha256 DEPENDENCIES.txt DEPENDENCY_OLEANS.sha256 \
    adopted/TotalRealK28.lean src/*.lean verification/status.tsv verification/environment.txt \
    verification/axioms.json verification/logs/*.log README.md VERIFICATION.md > Receipt.sha256 )
printf 'REPLAY_OK: exact constants and ideal/polynomial prime-power coefficient identities only; full S>D remains open.\n'
