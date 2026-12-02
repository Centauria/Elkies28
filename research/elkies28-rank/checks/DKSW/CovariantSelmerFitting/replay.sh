#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="${ELAN:-$HOME/.elan/bin/elan}"
TC=leanprover/lean4:v4.36.0
EXPECTED_LEAN=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
EXPECTED_MATHLIB=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
EXPECTED_DEDEKIND=15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4

"$ELAN" run "$TC" lean --version | tee "$HERE/logs/toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
rg -q "$EXPECTED_LEAN" "$HERE/logs/toolchain.log"
# Check the exact dependency revisions, not merely the toolchain label.
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = "$EXPECTED_MATHLIB"
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = "$EXPECTED_DEDEKIND"
{
  printf 'REPO %s\n' "$(git -C "$ROOT" rev-parse HEAD)"
  printf 'TREE %s\n' "$(git -C "$TREE" rev-parse HEAD)"
  printf 'EXPECTED_LEAN %s\n' "$EXPECTED_LEAN"
} > "$HERE/logs/revisions.txt"
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED: inherited system Lean library path' >&2; exit 2;; esac
printf '%s\n' "$LP" > "$HERE/logs/lean-path.txt"
cd "$HERE"
rm -rf build
mkdir -p build logs
: > logs/replay.log
: > logs/compile-times.log

compile() {
  local src="$1" out="$2" name="$3"
  (flock 9
    printf 'started %s %s\n' "$(date -u +%FT%TZ)" "$name" >> logs/compile-times.log
    env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
      -j 1 --tstack=400000 -R "$TREE/lean" -R "$HERE/sources" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
      -Dpp.unicode.fun=true -o "$HERE/build/$out" "$src"
    printf 'finished %s %s\n' "$(date -u +%FT%TZ)" "$name" >> logs/compile-times.log
  ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    > "logs/$name.log" 2>&1 || { cat "logs/$name.log"; exit 1; }
  test -s "build/$out"
  cat "logs/$name.log" >> logs/replay.log
  cat "logs/$name.log"
}

# The two accepted R44 sources are byte-identical copies and are rebuilt here.
compile "$HERE/sources/ClassicalAuxiliaryPoint.lean" \
  ClassicalAuxiliaryPoint.olean ClassicalAuxiliaryPoint
compile "$HERE/sources/ClassicalAuxiliaryInput.lean" \
  ClassicalAuxiliaryInput.olean ClassicalAuxiliaryInput
# The retained orientation dictionary is reused from the pinned layer-36 cache.
compile "$HERE/sources/CovariantSelmerFitting.lean" \
  CovariantSelmerFitting.olean CovariantSelmerFitting
compile "$HERE/sources/Inspect.lean" Inspect.olean Inspect

python3 - "$HERE" <<'PY'
from pathlib import Path
import hashlib, re, sys
D=Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
main=(D/'logs/CovariantSelmerFitting.log').read_text()
inspect=(D/'logs/Inspect.log').read_text()
for text,name,count in [(main,'main',8),(inspect,'inspect',8)]:
    rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
    assert len(rows)==count,(name,len(rows),count)
    for row in rows:
        got={x.strip() for x in row.split(',')}
        assert got <= allowed,(name,got)
    assert 'sorryAx' not in text
    assert 'declaration uses `sorry`' not in text
    assert not re.search(r'\berror(?:\(|:)',text,re.I)
for name in ['CovariantSelmerFitting.lean','Inspect.lean']:
    src=(D/'sources'/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',src,re.M),name
expected=[
 'DKSW.CovariantFitting.mem_fitt_baseChange_of_mem_sup_ker',
 'LayerRibetDatum.thetaSharp_mem_fitt_groupRing_baseChange_of_classical',
 'LayerRibetDatum.selmerCoefficientMap_polynomial_eq_inv_dkClassWord',
 'LayerRibetDatum.inv_dkClassWord_mem_fitt_fullMinusRing_baseChange_of_classical']
for name in expected:
    assert name in inspect,name
print('M6_COVARIANT_FITTING_REPLAY_OK: eight new principal reports, expanded signatures, standard axioms only.')
PY

sha256sum sources/ClassicalAuxiliaryPoint.lean sources/ClassicalAuxiliaryInput.lean \
  sources/CovariantSelmerFitting.lean sources/Inspect.lean replay.sh RESULT.md \
  "$TREE/lean/New/LiteratureInputs/BrumerStarkTheta.lean" > logs/sources.sha256
cat logs/sources.sha256
