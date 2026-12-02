#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$HERE"
ROOT="$(git rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
mkdir -p build
"$ELAN" run "$TC" lean --version > build/toolchain.log
grep -q 'version 4.36.0' build/toolchain.log
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
cmp -s deps/SelmerOrbitDeletion.lean \
  "$ROOT/research/elkies28-rank/checks/DKSW/SelmerMultipleOrbitDeletion/SelmerOrbitDeletion.lean"
cmp -s deps/SelmerMultipleOrbitDeletion.lean \
  "$ROOT/research/elkies28-rank/checks/DKSW/SelmerMultipleOrbitDeletion/SelmerMultipleOrbitDeletion.lean"
cmp -s deps/DyadicMinusSelmerDeletion.lean \
  "$ROOT/research/elkies28-rank/checks/DKSW/DyadicMinusSelmerDeletion/DyadicMinusSelmerDeletion.lean"
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED old Lean path' >&2; exit 2;;
esac
cd "$HERE"
printf '%s\n' "$LP" > build/lean-path.txt
test "$(sed -n '2p' "$ROOT/.scratch/dk-sw-layer-36/source-revision.txt")" = "$TC"
{
  printf 'locked_source_manifest %s\n' "$(sed -n '1p' "$ROOT/.scratch/dk-sw-layer-36/source-revision.txt")"
  printf 'git_resolved_root %s\n' "$(git -C "$TREE" rev-parse HEAD)"
  printf 'coordinator %s\n' "$(git -C "$ROOT" rev-parse HEAD)"
} > build/source-revision.txt
rm -f build/SelmerOrbitDeletion.olean build/SelmerMultipleOrbitDeletion.olean \
  build/DyadicMinusSelmerDeletion.olean build/OneRealPlaceReindex.olean \
  build/DyadicMinusMultipleOrbitDeletion.olean build/Inspect.olean \
  build/SelmerOrbitDeletion.log build/SelmerMultipleOrbitDeletion.log \
  build/DyadicMinusSelmerDeletion.log build/OneRealPlaceReindex.log \
  build/DyadicMinusMultipleOrbitDeletion.log build/Inspect.log
: > build/compile-times.log
compile_one() {
  local name="$1" srcroot="$2"
  printf 'started %s %s\n' "$name" "$(date -u +%FT%TZ)" >> build/compile-times.log
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$srcroot" -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
    -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/$name.olean" "$srcroot/$name.lean" \
    > "$HERE/build/$name.log" 2>&1 || {
      status=$?
      printf 'FAILED %s status=%s %s\n' "$name" "$status" "$(date -u +%FT%TZ)" \
        >> build/compile-times.log
      return "$status"
    }
  printf 'finished %s %s\n' "$name" "$(date -u +%FT%TZ)" >> build/compile-times.log
}
status=0
(
  set -e
  compile_one SelmerOrbitDeletion "$HERE/deps"
  compile_one SelmerMultipleOrbitDeletion "$HERE/deps"
  compile_one DyadicMinusSelmerDeletion "$HERE/deps"
  compile_one OneRealPlaceReindex "$HERE"
  compile_one DyadicMinusMultipleOrbitDeletion "$HERE"
  compile_one Inspect "$HERE"
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" || status=$?
cat build/compile-times.log
if [ -f build/OneRealPlaceReindex.log ]; then cat build/OneRealPlaceReindex.log; fi
if [ -f build/DyadicMinusMultipleOrbitDeletion.log ]; then
  cat build/DyadicMinusMultipleOrbitDeletion.log
fi
if [ "$status" -ne 0 ]; then
  for name in SelmerOrbitDeletion SelmerMultipleOrbitDeletion DyadicMinusSelmerDeletion Inspect; do
    if [ -f "build/$name.log" ]; then cat "build/$name.log" >&2; fi
  done
  exit "$status"
fi
for name in SelmerOrbitDeletion SelmerMultipleOrbitDeletion DyadicMinusSelmerDeletion \
    OneRealPlaceReindex DyadicMinusMultipleOrbitDeletion Inspect; do
  test -s "build/$name.olean"
done
python3 - <<'PY' | tee build/axiom-audit.log
from pathlib import Path
import re
D = Path('.')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected = {
    'SelmerOrbitDeletion': 8,
    'SelmerMultipleOrbitDeletion': 2,
    'DyadicMinusSelmerDeletion': 5,
    'OneRealPlaceReindex': 8,
    'DyadicMinusMultipleOrbitDeletion': 4,
    'Inspect': 12,
}
for name, count in expected.items():
    text = (D / 'build' / f'{name}.log').read_text()
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    assert len(rows) == count, (name, len(rows), count)
    for row in rows:
        got = {a.strip() for a in row.split(',')}
        assert got <= allowed, (name, got)
    assert not re.search(r'sorryAx|declaration uses sorry|\berror(?:\(|:)', text, re.I), name
for path in [
    D/'OneRealPlaceReindex.lean', D/'DyadicMinusMultipleOrbitDeletion.lean',
    D/'Inspect.lean', *sorted((D/'deps').glob('*.lean')),
]:
    source = path.read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         source, re.M), path
inspection = (D/'build'/'Inspect.log').read_text()
for theorem in (
    'fitt_baseChange_oneRealNative_eq_fitt_oneRealFundamental',
    'fitt_baseChange_initialSel_eq_terminalSel_mul_span_inverseEulerProd',
    'exists_mem_fitt_baseChange_terminalSel_of_mem_fitt_initialSel',
    'exists_mem_fitt_dyadicMinus_terminalSel_of_algebraMap_mem_fitt_initialSel',
):
    assert theorem in inspection, theorem
assert 'Fin n' in inspection
print('M5_DELETION_AND_ONE_REAL_REPLAY_OK: 39 standard-only axiom reports;')
print('fresh R39/R41/R43 source rebuild, exact residual/Fitting transport,')
print('multiple-orbit inverse-Frobenius base change, and expanded signatures verified.')
PY
sha256sum OneRealPlaceReindex.lean DyadicMinusMultipleOrbitDeletion.lean Inspect.lean \
  RESULT.md replay.sh deps/SelmerOrbitDeletion.lean deps/SelmerMultipleOrbitDeletion.lean \
  deps/DyadicMinusSelmerDeletion.lean \
  "$TREE/lean/New/Congruences/BrumerStark/NablaReindex.lean" \
  "$TREE/lean/New/Congruences/FirstOrder/RitterWeissRealPlace.lean" \
  "$TREE/lean/New/Congruences/FirstOrder/RitterWeissArchRoster.lean" \
  "$TREE/lean/New/Congruences/BrumerStark/SelmerRemovedPlaces.lean" \
  "$TREE/lean/New/Congruences/FirstOrder/RitterWeissMinusCoefficients.lean" \
  "$TREE/lean/Lib/General/Algebra/FittingIdealTensor.lean" > Sources.sha256
{
  printf 'LOCKED_SOURCE_MANIFEST %s\n' "$(sed -n '1p' "$ROOT/.scratch/dk-sw-layer-36/source-revision.txt")"
  printf 'TREE_git_resolved_root %s\n' "$(git -C "$TREE" rev-parse HEAD)"
  printf 'COORDINATOR_revision %s\n' "$(git -C "$ROOT" rev-parse HEAD)"
} >> Sources.sha256
cat Sources.sha256
cat build/axiom-audit.log
