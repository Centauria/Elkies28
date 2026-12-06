#!/usr/bin/env bash
set -u -o pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT=${1:-"$ROOT/.scratch/k28-bdf-tent-obstruction-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing replay status; choose a new output path' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || exit 65
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
(cd "$HERE" && sha256sum -c SOURCE.sha256) || exit $?
if rg -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$HERE/BDFTentObstruction.lean"; then
  exit 66
fi
{
  "$ELAN" run "$TC" lean --version
  printf 'BEGIN_UTC=%s\n' "$(date -u +%FT%TZ)"
  printf 'FRESH_DECLARATIONS=BDFTentObstruction\n'
  printf 'No upstream olean or External axiom imported; only the pinned base environment.\n'
  printf 'LEAN_PATH entries=%s\n%s\n' "$N" "$LP"
  sha256sum "$HERE/BDFTentObstruction.lean"
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
start=$SECONDS
if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/BDFTentObstruction.olean" "$HERE/BDFTentObstruction.lean" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/logs/BDFTentObstruction.log" 2>&1; then
  rc=0
else
  rc=$?
fi
printf '%s\tBDFTentObstruction\t%s\t%s\n' "$(date -u +%FT%TZ)" "$rc" "$((SECONDS-start))" > "$OUT/status.tsv"
cat "$OUT/logs/BDFTentObstruction.log"
[ "$rc" -eq 0 ] || exit "$rc"
python3 - "$OUT" <<'PY'
from pathlib import Path
import json,re,sys
out=Path(sys.argv[1])
log=(out/'logs/BDFTentObstruction.log').read_text()
allowed={'propext','Classical.choice','Quot.sound'}
records=[]
for name,body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",log,re.S):
    axioms={x.strip() for x in body.replace('\n',' ').split(',') if x.strip()}
    assert axioms <= allowed,(name,axioms)
    records.append({'declaration':name,'axioms':sorted(axioms)})
assert len(records)==7,len(records)
required={
 'Elkies28.BDFTentObstruction.bdfTentPhi_eq_closed',
 'Elkies28.BDFTentObstruction.bdfTentPhi_re_neg_of_pi_lt',
 'Elkies28.BDFTentObstruction.k28_bdfTentPhi_offCritical_re_neg',
 'Elkies28.BDFTentObstruction.k28OffCriticalPoint_re',
 'Elkies28.BDFTentObstruction.k28_exists_negative_tent_weight_in_proved_zero_region',
 'Elkies28.BDFTentObstruction.bdfTentPhi_re_criticalLine',
 'Elkies28.BDFTentObstruction.bdfTentPhi_re_criticalLine_nonneg'}
assert {r['declaration'] for r in records}==required,records
(out/'axioms.json').write_text(json.dumps(records,indent=2)+'\n')
printf='AXIOMS_OK: seven expanded declarations, standard axioms only\n'
print(printf,end='')
PY
printf 'END_UTC=%s\n' "$(date -u +%FT%TZ)" > "$OUT/finished.txt"
printf 'REPLAY_OK: literal BDF tent transform and scoped negative result only; no generation claim.\n'
