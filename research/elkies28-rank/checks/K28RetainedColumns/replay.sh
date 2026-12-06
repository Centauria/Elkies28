#!/usr/bin/env bash
# Fresh, serial replay of the retained-column and zero-column certificate.
# For a long VM invocation, resume disjoint ranges with RESUME=1 START=A END=B.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
ADOPT_SRC="$ROOT/research/elkies28-rank/checks/RawMatrixCertificate/src"
ADOPT_OLEAN="$ROOT/.scratch/review-elkies28-final/own-replay/olean"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-retained-columns-replay-v1"}
START=${START:-1}
RESUME=${RESUME:-0}

case "$OUT" in "$ROOT"/.scratch/*) ;; *) echo 'REPLAY_OUT must be under repo .scratch' >&2; exit 64;; esac
if [ -e "$OUT/status.tsv" ] && [ "$RESUME" != 1 ]; then
  echo "existing replay status $OUT/status.tsv; choose a fresh REPLAY_OUT or deliberate RESUME=1" >&2
  exit 64
fi
mkdir -p "$OUT/out" "$OUT/logs" "$HERE/verification"

python3 "$HERE/tools/generate_checks.py" >"$OUT/generator-audit.log" || exit $?
python3 "$HERE/tools/generate_order_checks.py" >>"$OUT/generator-audit.log" || exit $?
python3 "$HERE/tools/generate_dropped.py" >>"$OUT/generator-audit.log" || exit $?

(
  cd "$HERE"
  rg --files --no-ignore src tools replay.sh | sort | xargs sha256sum
) >"$OUT/new-sources.sha256" || exit $?
if [ -e "$OUT/status.tsv" ]; then
  cmp "$OUT/new-sources.sha256" "$OUT/new-sources.previous.sha256" || {
    echo 'sources changed during a resumed run; start a fresh REPLAY_OUT' >&2; exit 65; }
else
  cp "$OUT/new-sources.sha256" "$OUT/new-sources.previous.sha256"
  (
    cd "$ADOPT_SRC"
    rg --files -g '*.lean' | sort | xargs sha256sum
  ) >"$OUT/adopted-raw-matrix-sources.sha256" || exit $?
  (
    cd "$ADOPT_OLEAN"
    rg --files -g '*.olean' | sort | xargs sha256sum
  ) >"$OUT/adopted-raw-matrix-oleans.sha256" || exit $?
  : >"$OUT/status.tsv"
fi

LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo "pinned layer has $N rather than 14 entries" >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'non-pinned Lean path rejected' >&2; exit 65;; esac
test -f "$ADOPT_OLEAN/FullData/Exact.olean" || { echo 'accepted FullData cache missing' >&2; exit 65; }
if rg --no-ignore -n '^[[:space:]]*((private|protected|public)[[:space:]]+)*(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit)([[:space:]]|$)|native_decide|External\.|implemented_by' "$HERE/src"; then
  echo 'forbidden declaration or proof mechanism found in new Lean sources' >&2
  exit 66
fi
if [ ! -e "$OUT/environment.txt" ]; then
  {
    printf 'BEGIN_UTC=%s\n' "$(date -u +%FT%TZ)"
    printf 'HEAD=%s\n' "$(git -C "$ROOT" rev-parse HEAD)"
    printf 'BRANCH=%s\n' "$(git -C "$ROOT" branch --show-current)"
    printf 'COMPONENT=K28RetainedColumns; ordinary retained-column indexing and exact signed zero-column deletion only\n'
    printf 'ADOPTED_RAW_MATRIX_CACHE=%s\n' "$ADOPT_OLEAN"
    printf 'Fresh new modules are compiled below; accepted caches are dependencies, not new results.\n'
    "$ELAN" run "$TC" lean --version
    printf 'PINNED_LEAN_PATH_ENTRIES=%s\n%s\n' "$N" "$LP"
  } >"$OUT/environment.txt"
fi

MODULES=(K28RetainedColumns.AllEntriesLogic)
for i in $(seq 0 155); do
  printf -v G 'K28RetainedColumns.Checks.G%05d' "$i"
  MODULES+=("$G")
done
MODULES+=(
  K28RetainedColumns.AllEntryChecks
  K28RetainedColumns.OrderChecks
  K28RetainedColumns.DroppedData
  K28RetainedColumns.DroppedChecks
  K28RetainedColumns.SemanticsCore
  K28RetainedColumns.DroppedSemantics
  K28RetainedColumns
)
END=${END:-${#MODULES[@]}}
case "$START:$END" in *[!0-9:]*) echo 'START/END must be numeric' >&2; exit 64;; esac
[ "$START" -ge 1 ] && [ "$END" -le "${#MODULES[@]}" ] && [ "$START" -le "$END" ] || {
  echo "invalid batch $START..$END (module count ${#MODULES[@]})" >&2; exit 64; }

for ((idx=START; idx<=END; idx++)); do
  M=${MODULES[idx-1]}
  case "$M" in
    K28RetainedColumns) S="$HERE/src/K28RetainedColumns.lean";;
    *) S="$HERE/src/${M//./\/}.lean";;
  esac
  O="$OUT/out/${M//./\/}.olean"
  mkdir -p "$(dirname "$O")"
  if awk -F '\t' -v m="$M" '$2==m{found=1} END{exit found?0:1}' "$OUT/status.tsv"; then
    echo "module $M already has a status; refusing duplicate compilation" >&2
    exit 67
  fi
  LOG="$OUT/logs/$M.log"
  if [ -e "$LOG" ]; then
    mv "$LOG" "$LOG.previous-$(date -u +%Y%m%dT%H%M%SZ)"
  fi
  TMP="$O.tmp-$BASHPID"
  rm -f "$TMP"
  BEGIN=$(date -u +%FT%TZ)
  T0=$SECONDS
  if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$ADOPT_OLEAN:$LP" \
      "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$TMP" "$S" ) \
      9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" >"$LOG" 2>&1; then RC=0; else RC=$?; fi
  FINISH=$(date -u +%FT%TZ)
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$FINISH" "$M" "$RC" "$((SECONDS-T0))" "$BEGIN" \
    "$(sha256sum "$S" | cut -d' ' -f1)" >>"$OUT/status.tsv"
  cat "$LOG"
  if [ "$RC" -eq 0 ]; then
    mv "$TMP" "$O" || exit $?
    sha256sum "$O" >>"$OUT/new-oleans.sha256"
  else
    rm -f "$TMP"
    exit "$RC"
  fi
done

DONE=$(wc -l <"$OUT/status.tsv")
if [ "$DONE" -eq "${#MODULES[@]}" ] && [ "$END" -eq "${#MODULES[@]}" ]; then
  python3 - "$OUT" 187 <<'PY'
from pathlib import Path
import json,re,sys
out=Path(sys.argv[1]); reports=[]
for f in sorted((out/'logs').glob('*.log')):
    if '.previous-' in f.name: continue
    text=f.read_text()
    for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text):
        ax=[] if m[3] is None else [x.strip() for x in m[3].split(',')]
        reports.append({'file':f.name,'name':m[1],'axioms':ax})
bad=[x for x in reports if not set(x['axioms']) <= {'propext','Classical.choice','Quot.sound'}]
assert len(reports)==int(sys.argv[2]),(len(reports),sys.argv[2])
assert not bad,bad
(out/'axioms.json').write_text(json.dumps({'count':len(reports),'unexpected':bad,'reports':reports},indent=2)+'\n')
print('AXIOMS_OK',len(reports),'standard-only original #print axioms reports')
PY
  RC=$?
  [ "$RC" -eq 0 ] || exit "$RC"
  printf 'END_UTC=%s\n' "$(date -u +%FT%TZ)" >"$OUT/finished.txt"
  printf 'REPLAY_OK: exact ordered retained indexing and 307 signed zero columns; no class relation/generation claim.\n'
else
  printf 'BATCH_OK: %s of %s modules have successful raw exit status.\n' "$DONE" "${#MODULES[@]}"
fi
