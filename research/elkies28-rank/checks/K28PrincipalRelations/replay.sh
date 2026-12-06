#!/usr/bin/env bash
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
REL="$ROOT/.scratch/k28-relation-producers-replay-v1/out"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-principal-relations-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose a fresh REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/src" "$OUT/out" "$OUT/logs" "$HERE/verification/logs"
cp "$HERE/src/K28UniversalPrincipalRelations.lean" "$HERE/src/K28RawPrincipalRelations.lean" "$OUT/src/"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo "wrong LEAN_PATH entry count: $N" >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'forbidden /opt Lean path' >&2; exit 65;; esac
( cd "$HERE" && sha256sum -c SOURCE.sha256 ) >"$OUT/source-check.txt" 2>&1 || { cat "$OUT/source-check.txt"; exit 66; }
sha256sum -c "$HERE/DEPENDENCIES.sha256" >"$OUT/dependency-check.txt" 2>&1 || { tail -30 "$OUT/dependency-check.txt"; exit 67; }
if rg -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$OUT/src"/*.lean; then
  echo 'forbidden declaration or proof shortcut' >&2
  exit 68
fi
{
  "$ELAN" run "$TC" lean --version
  printf 'BEGIN_UTC=%s\n' "$(date -u +%FT%TZ)"
  printf 'FRESH_MODULES=K28UniversalPrincipalRelations,K28RawPrincipalRelations\n'
  printf 'ADOPTED_CACHE_ROOTS=%s,%s\n' "$REL" "$CORE"
  printf 'Adopted caches are dependencies only; no upstream rebuild is claimed.\n'
  printf 'LEAN_PATH_ENTRIES=%s\n%s\n' "$N" "$LP"
  sha256sum "$OUT/src"/*.lean
  printf 'SOURCE_MANIFEST_SHA256='
  sha256sum "$HERE/SOURCE.sha256" | awk '{print $1}'
  printf 'DEPENDENCY_MANIFEST_SHA256='
  sha256sum "$HERE/DEPENDENCIES.sha256" | awk '{print $1}'
  printf 'DEPENDENCY_FILES_VERIFIED='
  wc -l <"$OUT/dependency-check.txt"
} >"$OUT/environment.txt"
: >"$OUT/status.tsv"
BASE="$OUT/out:$REL:$CORE:$LP"
for M in K28UniversalPrincipalRelations K28RawPrincipalRelations; do
  START_UTC=$(date -u +%FT%TZ)
  START=$SECONDS
  if ( flock 9; env -u LEAN_PATH LEAN_PATH="$BASE" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/$M.olean" "$OUT/src/$M.lean" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" >"$OUT/logs/$M.log" 2>&1; then
    RC=0
  else
    RC=$?
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$START_UTC" "$(date -u +%FT%TZ)" "$M" "$RC" "$((SECONDS-START))" "$M.olean" | tee -a "$OUT/status.tsv"
  cat "$OUT/logs/$M.log"
  [ "$RC" -eq 0 ] || exit "$RC"
done
python3 - "$OUT" 16 <<'PY'
from pathlib import Path
import re,json,sys
out=Path(sys.argv[1])
reports=[]
for f in sorted((out/'logs').glob('*.log')):
    text=f.read_text()
    pat=r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    for m in re.finditer(pat,text):
        axioms=[] if m[3] is None else [x.strip() for x in m[3].split(',') if x.strip()]
        reports.append({'file':f.name,'name':m[1],'axioms':axioms})
allowed={'propext','Classical.choice','Quot.sound'}
bad=[r for r in reports if not set(r['axioms'])<=allowed]
assert len(reports)==int(sys.argv[2]),(len(reports),sys.argv[2])
assert not bad,bad
(out/'axioms.json').write_text(json.dumps({
    'count':len(reports),'allowed':sorted(allowed),'unexpected':bad,'reports':reports
},indent=2)+'\n')
print('AXIOMS_OK',len(reports),'standard-only reports')
PY
RC=$?
[ "$RC" -eq 0 ] || exit "$RC"
printf 'END_UTC=%s\nSCOPE=universal_and_raw_principal_relation_producers_only; no full CSR, generation, class number, or integral exactness claim\n' "$(date -u +%FT%TZ)" >"$OUT/finished.txt"
cp "$OUT/status.tsv" "$OUT/environment.txt" "$OUT/axioms.json" "$OUT/finished.txt" "$HERE/verification/"
for M in K28UniversalPrincipalRelations K28RawPrincipalRelations; do
  cp "$OUT/logs/$M.log" "$HERE/verification/logs/$M.final.log"
done
(
  cd "$HERE"
  rg --files -uuu README.md VERIFICATION.md MEMBER_SCOPE.md SOURCE.sha256 DEPENDENCIES.sha256 replay.sh verification |
    sort | xargs sha256sum >Receipt.sha256
)
printf 'REPLAY_OK: fresh universal/raw principal relation producers; full ordinary presentation remains open.\n'
