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
BUILD="$HERE/build/replay"
LOGS="$HERE/logs/replay"

"$ELAN" run "$TC" lean --version | tee "$HERE/logs/toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
rg -q "$EXPECTED_LEAN" "$HERE/logs/toolchain.log"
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
rm -rf "$BUILD" "$LOGS"
mkdir -p "$BUILD" "$LOGS"
: > logs/replay.log
: > logs/compile-times.log

compile() {
  local name="$1"
  printf 'started %s %s\n' "$(date -u +%FT%TZ)" "$name" >> logs/compile-times.log
  if env -u LEAN_PATH LEAN_PATH="$BUILD:$LP" "$ELAN" run "$TC" lean \
      -j 1 --tstack=400000 -R "$TREE/lean" -R "$HERE/sources" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
      -Dpp.unicode.fun=true -o "$BUILD/$name.olean" "$HERE/sources/$name.lean" \
      > "$LOGS/$name.log" 2>&1; then
    :
  else
    status=$?
    cat "$LOGS/$name.log"
    exit "$status"
  fi
  test -s "$BUILD/$name.olean"
  printf 'finished %s %s\n' "$(date -u +%FT%TZ)" "$name" >> logs/compile-times.log
  cat "$LOGS/$name.log" >> logs/replay.log
  cat "$LOGS/$name.log"
}

# Rebuild the two accepted R44 sources; do not reuse their retained olean files.
compile ClassicalAuxiliaryPoint
compile ClassicalAuxiliaryInput
# Rebuild old m7's supported-cone dependency and the new actual-index core.
compile DyadicSupportedCone
compile DyadicActualIndex
compile Signature

python3 - "$HERE" <<'PY'
from pathlib import Path
import re, sys
D=Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
checks={
 'ClassicalAuxiliaryPoint':2,
 'ClassicalAuxiliaryInput':5,
 'DyadicSupportedCone':4,
 'DyadicActualIndex':2,
 'Signature':2,
}
for name,count in checks.items():
    text=(D/'logs/replay'/f'{name}.log').read_text()
    rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
    assert len(rows)==count,(name,len(rows),count)
    for row in rows:
        got={x.strip() for x in row.split(',')}
        assert got <= allowed,(name,got)
    assert 'sorryAx' not in text,name
    assert 'declaration uses `sorry`' not in text,name
    assert not re.search(r'\berror(?:\(|:)',text,re.I),name
for path in (D/'sources').glob('*.lean'):
    source=path.read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',source,re.M),path
signature=(D/'logs/replay/Signature.log').read_text()
for name in [
 'New.OddPart.SelmerLayer.LayerRibetDatum.DyadicActualIndex.extend_project_eq_of_decomp',
 'New.OddPart.SelmerLayer.LayerRibetDatum.DyadicActualIndex.ofSquare',
 'IntegralRibetIndex']:
    assert name in signature,name
source=(D/'sources/DyadicActualIndex.lean').read_text()
assert 'dyadic_ribetIndexComparison_of_layer_cone_of_classCoeff' in source
assert 'localGlobalSquare' in source
assert '(A : D.ConeArithmetic M)' not in source
print('M1_DYADIC_ACTUAL_INDEX_REPLAY_OK: R44+supported-cone rebuilt; actual-square index and expanded signatures; standard axioms only.')
PY

sha256sum sources/ClassicalAuxiliaryPoint.lean sources/ClassicalAuxiliaryInput.lean \
  sources/DyadicSupportedCone.lean sources/DyadicActualIndex.lean sources/Signature.lean \
  replay.sh RESULT.md > logs/sources.sha256
cat logs/compile-times.log
cat logs/sources.sha256
