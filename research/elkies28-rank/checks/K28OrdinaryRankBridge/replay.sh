#!/usr/bin/env bash
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
RAW="$ROOT/.scratch/review-elkies28-final/own-replay/olean"
BDF="$ROOT/.scratch/bdf-localization-replay-v2/out"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-ordinary-rank-bridge-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing replay status; choose a fresh REPLAY_OUT under this member directory' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo 'requires exactly 14 pinned LEAN_PATH entries' >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'REFUSED /opt fallback' >&2; exit 65;; esac
(cd "$HERE" && sha256sum -c SOURCE.sha256 && sha256sum -c DEPENDENCY_OLEANS.sha256) || exit $?
if rg --no-ignore -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$HERE/src"/*.lean; then
  echo 'forbidden declaration or proof mechanism' >&2
  exit 66
fi
{
  "$ELAN" run "$TC" lean --version
  printf 'BEGIN_UTC=%s\nCOMPONENT=K28OrdinaryRankBridge\n' "$(date -u +%FT%TZ)"
  printf 'FRESH_MODULES=K28OrdinaryRankBridge\nADOPTED_CACHES_NOT_FRESH=%s\n%s\n' "$RAW" "$BDF"
  printf 'LEAN_PATH_BASE_ENTRIES=%s\n%s\n' "$N" "$LP"
  cat "$HERE/DEPENDENCIES.txt"
  cat "$HERE/SOURCE.sha256"
  cat "$HERE/DEPENDENCY_OLEANS.sha256"
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
START=$(date -u +%FT%TZ)
if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$BDF:$RAW:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/K28OrdinaryRankBridge.next.olean" "$HERE/src/K28OrdinaryRankBridge.lean" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/logs/K28OrdinaryRankBridge.log" 2>&1; then
  RC=0
else
  RC=$?
fi
printf 'START_UTC=%s\nEND_UTC=%s\nRAW_LEAN_EXIT_CODE=%s\n' "$START" "$(date -u +%FT%TZ)" "$RC" > "$OUT/finished.txt"
printf '%s\tK28OrdinaryRankBridge\t%s\n' "$(date -u +%FT%TZ)" "$RC" > "$OUT/status.tsv"
cat "$OUT/logs/K28OrdinaryRankBridge.log"
[ "$RC" -eq 0 ] || exit "$RC"
mv "$OUT/out/K28OrdinaryRankBridge.next.olean" "$OUT/out/K28OrdinaryRankBridge.olean"
mkdir -p "$HERE/verification/logs"
cp "$OUT/logs/K28OrdinaryRankBridge.log" "$HERE/verification/logs/"
python3 - "$OUT" 12 <<'PY'
from pathlib import Path
import re,json,sys
out=Path(sys.argv[1]); reports=[]
for f in sorted((out/'logs').glob('*.log')):
    for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",f.read_text()):
        ax=[] if m[3] is None else [x.strip() for x in m[3].split(',')]
        reports.append({'file':f.name,'name':m[1],'axioms':ax})
bad=[x for x in reports if not set(x['axioms'])<={'propext','Classical.choice','Quot.sound'}]
assert len(reports)==int(sys.argv[2]),(len(reports),sys.argv[2],reports)
assert not bad,bad
(out/'axioms.json').write_text(json.dumps({'count':len(reports),'unexpected':bad,'reports':reports},indent=2)+'\n')
print('AXIOMS_OK',len(reports),'standard-only reports')
PY
cp "$OUT/status.tsv" "$OUT/environment.txt" "$OUT/finished.txt" "$OUT/axioms.json" "$HERE/verification/"
( cd "$HERE" && { rg --files -uuu src verification; printf '%s\n' README.md VERIFICATION.md MEMBER_SCOPE.md DEPENDENCIES.txt SOURCE.sha256 DEPENDENCY_OLEANS.sha256 replay.sh; } | sort | xargs sha256sum > Receipt.sha256 && sha256sum -c Receipt.sha256 > /dev/null )
printf 'REPLAY_OK: semantic/rank bridge only; full ordinary generation and integral exactness remain separate producers.\n'
