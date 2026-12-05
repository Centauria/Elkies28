#!/usr/bin/env bash
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
SRC="$HERE/src"
OUT=${REPLAY_OUT:-"$ROOT/.scratch/bdf-localization-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { printf 'REFUSED existing %s; choose new REPLAY_OUT\n' "$OUT" >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo 'exactly 14 pinned LEAN_PATH entries required' >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'REFUSED non-pinned path' >&2; exit 65;; esac
if rg -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$SRC"/*.lean; then echo REFUSED >&2; exit 66; fi
{
  "$ELAN" run "$TC" lean --version
  printf 'BEGIN_UTC=%s\nLEAN_PATH entries=%s\n%s\n' "$(date -u +%FT%TZ)" "$N" "$LP"
  printf 'TauCeti comes from its pinned package source, not prebuilt oleans. All component modules fresh built.\n'
  sha256sum "$SRC"/*.lean
} > "$OUT/environment.txt"
compile() {
  local m=$1
  local rel=${m//./\/}
  mkdir -p "$OUT/out/$(dirname "$rel")" "$OUT/logs/$(dirname "$rel")"
  local start=$SECONDS
  ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$LP" "$ELAN" run "$TC" \
      lean -j1 --tstack=400000 --root="$SRC" -o "$OUT/out/$rel.olean" "$SRC/$rel.lean" ) \
    9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/logs/$rel.log" 2>&1
  local rc=$?; printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$m" "$rc" "$((SECONDS-start))" | tee -a "$OUT/status.tsv"
  [ "$rc" -eq 0 ] || { tail -70 "$OUT/logs/$rel.log"; exit "$rc"; }
}
: > "$OUT/status.tsv"
while IFS= read -r m; do compile "$m" || exit $?; done < "$HERE/tauceti-build-order.txt"
for m in HKill ClassCountIndexReduction ClassRankMatrix LocalizationAdapter ExactW RamifiedAdapter ExactWClass BDFAdapter Certificate BKLocalConstants PrattCertificates K28Cubic K28CubicCoverage Audit ThresholdAudit; do compile "$m" || exit $?; done
python3 - "$HERE" "$OUT" <<'PY'
from pathlib import Path
import re,json,sys
here,out=map(Path,sys.argv[1:])
allowed={'propext','Classical.choice','Quot.sound'}
rows=[]
for p in sorted((out/'logs').rglob('*.log')):
 s=p.read_text()
 for name,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s,re.S):
  ax={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in a.replace('\n',' ').split(',') if x.strip()}
  assert ax<=allowed,(str(p),name,ax)
  rows.append({'module':str(p.relative_to(out)),'declaration':name,'axioms':sorted(ax)})
assert len(rows)>0
status=(out/'status.tsv').read_text().splitlines()
assert len(status)==27,len(status)
assert all(x.split('\t')[2]=='0' for x in status),status
for k in ('twoSpan_of_bdf_small_prime_generation','smallPrimeClasses_subset_closure_primeNorm','threshold_200440'):
 assert any(r['declaration'].endswith(k) for r in rows),k
(out/'axioms.json').write_text(json.dumps(rows,indent=2)+'\n')
print(f'BDF_LOCALIZATION_REPLAY_OK: 27 modules including 12 pinned TauCeti dependencies, {len(rows)} clean axiom reports')
PY
rc=$?; [ "$rc" -eq 0 ] || exit "$rc"
cp "$OUT/logs/Certificate.log" "$OUT/logs/Audit.log" "$OUT/logs/ThresholdAudit.log" "$OUT/axioms.json" "$OUT/status.tsv" "$OUT/environment.txt" "$HERE/verification/"
printf 'SUCCESS: BDF/localization and actual cubic coverage fully replayed; not analytic BDF generation or hg.\n' | tee "$OUT/SUCCESS.txt" "$HERE/verification/SUCCESS.txt"
cp "$OUT/status.tsv" "$HERE/verification/build-order-status.tsv"
( cd "$HERE" && sha256sum replay.sh tauceti-build-order.txt verification/Certificate.log verification/Audit.log verification/ThresholdAudit.log verification/axioms.json verification/status.tsv verification/environment.txt verification/SUCCESS.txt > Receipt.sha256 )
