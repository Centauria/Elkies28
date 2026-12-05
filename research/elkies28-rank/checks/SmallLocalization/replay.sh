#!/usr/bin/env bash
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
D2="$ROOT/.scratch/large-ramified-replay-v1/out"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
SRC="$HERE/src"; OUT=${REPLAY_OUT:-"$ROOT/.scratch/small-localization-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose a new REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}'); [ "$N" -eq 14 ] || exit 65
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
if rg -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$SRC"/*.lean; then exit 66; fi
{
 "$ELAN" run "$TC" lean --version
 printf 'BEGIN_UTC=%s\nLEAN_PATH entries=%s\n%s\n' "$(date -u +%FT%TZ)" "$N" "$LP"
 printf 'Fresh all nine modules. Accepted fixed-67 cache plus LargeRamified/recompiled factor-cover cache only. D7 factor transport includes the reviewed map/comap proof repair.\n'
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
for m in K28SmallResidueTwo K28SmallResidueEleven K28SmallResidueThirteen K28SmallResidueFactor K28SmallLocalization K28SmallPlaces K28SmallBadLocalization K28SmallS0Bridge K28SmallAudit; do
 start=$SECONDS
 ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$D2:$CORE:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/$m.olean" "$SRC/$m.lean" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/logs/$m.log" 2>&1
 rc=$?; printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$m" "$rc" "$((SECONDS-start))" | tee -a "$OUT/status.tsv"
 [ "$rc" -eq 0 ] || { tail -70 "$OUT/logs/$m.log"; exit "$rc"; }
done
python3 - "$HERE" "$OUT" <<'PY'
from pathlib import Path
import re,json,sys
here,out=map(Path,sys.argv[1:])
s=(out/'logs/K28SmallAudit.log').read_text()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s,re.S)
allowed={'propext','Classical.choice','Quot.sound'}
parsed={n:{x.strip() for x in a.replace('\n',' ').split(',') if x.strip()} for n,a in rows}
assert len(rows)==8,len(rows)
assert all(a<=allowed for a in parsed.values()),parsed
for k in ('redundantPrimeClassGroupEquiv','smallPlaces_sdiff_classTorsionRank2','smallBadPlaces_eq_smallPlaces','withoutResidueTwo_smallPlaces'):
 assert any(n.endswith(k) for n in parsed),k
status=(out/'status.tsv').read_text().splitlines()
assert len(status)==9 and all(x.split('\t')[2]=='0' for x in status),status
(out/'axioms.json').write_text(json.dumps({n:sorted(a) for n,a in parsed.items()},indent=2)+'\n')
print('SMALL_LOCALIZATION_REPLAY_OK: residue-degree-two deletions preserve true localized class groups and two-ranks; 8 clean reports')
PY
rc=$?; test "$rc" = 0 || exit "$rc"
cp "$OUT/logs/K28SmallAudit.log" "$OUT/axioms.json" "$OUT/status.tsv" "$OUT/environment.txt" "$HERE/verification/"
printf 'SUCCESS: actual small-place residue deletion preserves localized class group/rank; not gS=13.\n' | tee "$OUT/SUCCESS.txt" "$HERE/verification/SUCCESS.txt"
( cd "$HERE" && sha256sum replay.sh verification/* > Receipt.sha256; find src -name '*.lean' -type f -print0 | sort -z | xargs -0 sha256sum > SOURCE.sha256 )
