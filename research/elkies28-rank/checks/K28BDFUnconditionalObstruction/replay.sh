#!/usr/bin/env bash
set -u -o pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
MAX="$ROOT/.scratch/k28-maximal-order-replay-v1/out"
ADOPTED="$ROOT/.scratch/elkies28-smxbzai3k-m5-review/fresh/out"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$HERE/replay"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing replay status; choose a fresh REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo "expected 14 LEAN_PATH entries, got $N" >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'non-pinned toolchain path' >&2; exit 65;; esac
(cd "$HERE" && sha256sum -c SOURCE.sha256) || exit $?
sha256sum -c "$HERE/DEPENDENCY_OLEANS.sha256" || exit $?
if rg --no-ignore -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' \
  "$HERE/src/K28BDFUnconditionalObstruction.lean" "$HERE/src/Audit.lean"; then
  echo 'forbidden source construct' >&2
  exit 66
fi
{
  "$ELAN" run "$TC" lean --version
  printf 'BEGIN_UTC=%s\nCOMPONENT=K28BDFUnconditionalObstruction+Audit\n' "$(date -u +%FT%TZ)"
  printf 'FRESH_MODULES=K28BDFUnconditionalObstruction Audit\n'
  printf 'ADOPTED_MAXIMAL_ORDER_CACHE=%s\nADOPTED_TOTAL_REAL_CACHE=%s\n' "$MAX" "$ADOPTED"
  printf 'These adopted caches were not rebuilt in this replay.\n'
  printf 'BRANCH=%s\n' "$(git -C "$ROOT" branch --show-current)"
  printf 'LEAN_PATH entries=%s\n%s\n' "$N" "$LP"
  printf 'SOURCE_SHA256\n'
  (cd "$HERE" && sha256sum src/K28BDFUnconditionalObstruction.lean src/Audit.lean work/bdf_unconditional_audit.py)
  printf 'DEPENDENCY_SHA256_FILE=%s\n' "$HERE/DEPENDENCY_OLEANS.sha256"
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
compile_one() {
  local module=$1 start_utc start_sec end_utc end_sec rc elapsed
  start_utc=$(date -u +%FT%TZ); start_sec=$(date +%s)
  if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$ADOPTED:$MAX:$LP" \
      "$ELAN" run "$TC" lean -j1 --tstack=400000 \
      -o "$OUT/out/$module.olean" "$HERE/src/$module.lean" ) \
      9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
      > "$OUT/logs/$module.log" 2>&1; then rc=0; else rc=$?; fi
  end_utc=$(date -u +%FT%TZ); end_sec=$(date +%s); elapsed=$((end_sec-start_sec))
  printf '%s\t%s\t%s\t%s\t%s\n' "$start_utc" "$end_utc" "$module" "$rc" "$elapsed" \
    | tee -a "$OUT/status.tsv"
  cat "$OUT/logs/$module.log"
  return "$rc"
}
compile_one K28BDFUnconditionalObstruction || exit $?
compile_one Audit || exit $?
python3 - "$OUT" 7 <<'PY'
from pathlib import Path
import json,re,sys
out=Path(sys.argv[1]); reports=[]
for f in sorted((out/'logs').glob('*.log')):
 for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",f.read_text(),re.S):
  ax=[] if m[3] is None else [x.strip() for x in m[3].replace('\n',' ').split(',')]
  reports.append({'file':f.name,'name':m[1],'axioms':ax})
bad=[x for x in reports if not set(x['axioms']) <= {'propext','Classical.choice','Quot.sound'}]
assert len(reports)==int(sys.argv[2]),(len(reports),sys.argv[2],reports)
assert not bad,bad
(out/'axioms.json').write_text(json.dumps({'count':len(reports),'unexpected':bad,'reports':reports},indent=2)+'\n')
print('AXIOMS_OK',len(reports),'standard-only reports')
PY
rc=$?
[ "$rc" -eq 0 ] || exit "$rc"
printf 'END_UTC=%s\n' "$(date -u +%FT%TZ)" >> "$OUT/environment.txt"
(
  cd "$HERE"
  sha256sum replay.sh SOURCE.sha256 DEPENDENCY_OLEANS.sha256 \
    src/K28BDFUnconditionalObstruction.lean src/Audit.lean README.md RESULT.md \
    work/bdf_unconditional_audit.py work/bdf_unconditional_200440.out
  sha256sum "$OUT/status.tsv" "$OUT/environment.txt" "$OUT/axioms.json" "$OUT/logs"/*.log
) > "$OUT/Receipt.sha256"
printf 'REPLAY_OK: exact negative BDF cutoff certificate only; ordinary generation and exact integral kernel remain open.\n'
