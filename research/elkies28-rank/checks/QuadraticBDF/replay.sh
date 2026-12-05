#!/usr/bin/env bash
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
BDF="$ROOT/.scratch/bdf-localization-replay-v2/out"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
SRC="$HERE/src"; OUT=${REPLAY_OUT:-"$ROOT/.scratch/quadratic-bdf-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose a new REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}'); [ "$N" -eq 14 ] || exit 65
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
if rg -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$SRC"/*.lean; then exit 66; fi
{
 "$ELAN" run "$TC" lean --version
 printf 'BEGIN_UTC=%s\nLEAN_PATH entries=%s\n%s\n' "$(date -u +%FT%TZ)" "$N" "$LP"
 printf 'Fresh AnalyticInterface, generic Landau package, backward dictionary, nonvanishing, BDF selector and compatibility. Accepted BDF and fixed-67 cached core only. No External axioms.\n'
 sha256sum "$SRC/AnalyticInterface.lean"
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
for m in AnalyticInterface QuadraticLandauBridge K28QuadraticBackward K28QuadraticInfinity K28QuadraticDegree K28QuadraticFactorization K28QuadraticFrobenius Audit K28QuadraticZeroFree K28BDFQuadraticSelector K28BDFQuadraticZeroFree CompatibilityLayer; do
 start=$SECONDS
 ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$BDF:$CORE:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/$m.olean" "$SRC/$m.lean" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/logs/$m.log" 2>&1
 rc=$?; printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$m" "$rc" "$((SECONDS-start))" | tee -a "$OUT/status.tsv"
 [ "$rc" -eq 0 ] || { tail -80 "$OUT/logs/$m.log"; exit "$rc"; }
done
python3 - "$HERE" "$OUT" <<'PY'
from pathlib import Path
import re,json,sys
here,out=map(Path,sys.argv[1:])
allowed={'propext','Classical.choice','Quot.sound'}
records=[]
for p in sorted((out/'logs').glob('*.log')):
 s=p.read_text()
 for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s,re.S):
  ax={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in a.replace('\n',' ').split(',') if x.strip()}
  assert ax<=allowed,(p,n,ax)
  records.append({'log':p.name,'declaration':n,'axioms':sorted(ax)})
assert len(records)>0
for key in ('k28_refined_quadratic_factorization','k28_ray_class_dictionary','k28_classQuadraticH_poleRemovedZeta_factorization','k28_classQuadraticH_poleRemovedZeta_ne_zero_of_re_gt','k28_200440_twoSpan_or_zeroFreeRayClassObstructor','zetaGammaFactor_eq_realPlaces_mul_heckeCompletionFactor'):
 assert any(r['declaration'].endswith(key) for r in records),key
status=(out/'status.tsv').read_text().splitlines()
assert len(status)==12 and all(x.split('\t')[2]=='0' for x in status),status
(out/'axioms.json').write_text(json.dumps(records,indent=2)+'\n')
print(f'QUADRATIC_CFT_ANALYTIC_REPLAY_OK: 12 fresh modules including AnalyticInterface; {len(records)} clean axiom reports')
PY
rc=$?; [ "$rc" -eq 0 ] || exit "$rc"
cp "$OUT/logs/Audit.log" "$OUT/logs/K28QuadraticZeroFree.log" "$OUT/logs/K28BDFQuadraticZeroFree.log" "$OUT/axioms.json" "$OUT/status.tsv" "$OUT/environment.txt" "$HERE/verification/"
printf 'SUCCESS: actual quadratic CFT/Landau generators with Re>31/32 only; BDF/half-plane and hg remain open.\n' | tee "$OUT/SUCCESS.txt" "$HERE/verification/SUCCESS.txt"
( cd "$HERE" && sha256sum replay.sh verification/* > Receipt.sha256; find src -name '*.lean' -type f -print0 | sort -z | xargs -0 sha256sum > SOURCE.sha256 )
