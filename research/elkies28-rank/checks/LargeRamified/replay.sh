#!/usr/bin/env bash
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
SRC="$HERE/src"; OUT=${REPLAY_OUT:-"$ROOT/.scratch/large-ramified-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose a new REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}'); [ "$N" -eq 14 ] || exit 65
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
if rg -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$SRC"/*.lean; then exit 66; fi
{
 "$ELAN" run "$TC" lean --version
 printf 'BEGIN_UTC=%s\nLEAN_PATH entries=%s\n%s\n' "$(date -u +%FT%TZ)" "$N" "$LP"
 printf 'Fresh every module in this package. Accepted cached Lean-4.36 fixed-67 dependency only, specifically FactorRingTransport and local class APIs.\n'
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
for m in K28RepeatedLiteral BigPrimeKummer K28BigPrimeDecomposition K28LargeRamifiedDecompositions CoreLocalization CoreExactW CoreRamifiedAdapter CoreExactWClass K28LargeRamifiedFactorCover K28LargeRamifiedKernel K28LargeRamifiedAudit; do
 start=$SECONDS
 ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$CORE:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/$m.olean" "$SRC/$m.lean" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/logs/$m.log" 2>&1
 rc=$?; printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$m" "$rc" "$((SECONDS-start))" | tee -a "$OUT/status.tsv"
 [ "$rc" -eq 0 ] || { tail -70 "$OUT/logs/$m.log"; exit "$rc"; }
done
python3 - "$HERE" "$OUT" <<'PY'
from pathlib import Path
import re,json,sys
here,out=map(Path,sys.argv[1:])
s=(out/'logs/K28LargeRamifiedAudit.log').read_text()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s,re.S)
allowed={'propext','Classical.choice','Quot.sound'}
parsed={n:{x.strip() for x in a.replace('\n',' ').split(',') if x.strip()} for n,a in rows}
assert len(rows)==8,len(rows)
assert all(a<=allowed for a in parsed.values()),parsed
for key in ('newPlaces_eq_sixPlaces','smallPlaces_eq_factorPrimesAbove','largeRamified_hcover','largeRamified_hrel','ker_small_to_full_modTwo'):
 assert any(n.endswith(key) for n in parsed),key
status=(out/'status.tsv').read_text().splitlines()
assert len(status)==11 and all(x.split('\t')[2]=='0' for x in status),status
(out/'axioms.json').write_text(json.dumps({n:sorted(a) for n,a in parsed.items()},indent=2)+'\n')
print('RAMIFIED_LOCALIZATION_REPLAY_OK: actual six-place cover, hcover/hrel, and exact mod-two localized kernel; 8 standard-only reports')
PY
rc=$?; test "$rc" = 0 || exit "$rc"
cp "$OUT/logs/K28LargeRamifiedAudit.log" "$OUT/axioms.json" "$OUT/status.tsv" "$HERE/verification/"
cp "$OUT/environment.txt" "$HERE/verification/"
printf 'SUCCESS: large ramified factor cover and exact mod-two localization kernel compiled; not dimW=2 or hg.\n' | tee "$OUT/SUCCESS.txt" "$HERE/verification/SUCCESS.txt"
( cd "$HERE" && sha256sum replay.sh verification/* > Receipt.sha256; find src -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum > SOURCE.sha256 )
