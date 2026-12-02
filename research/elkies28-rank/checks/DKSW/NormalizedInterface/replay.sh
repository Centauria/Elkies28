#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
R49="$ROOT/research/elkies28-rank/checks/DKSW/CovariantSelmerFitting/sources"
R55="$ROOT/research/elkies28-rank/checks/DKSW/FullRaySelmer"
AWAY="$ROOT/research/elkies28-rank/checks/DKSW/AwayTwo"
DUAL="$ROOT/research/elkies28-rank/checks/DKSW/FullDualFitting"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
EXPECTED_LEAN=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
EXPECTED_MATHLIB=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
EXPECTED_DEDEKIND=15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4

"$ELAN" run "$TC" lean --version | tee "$HERE/replay-build-toolchain.log"
rg -q "$EXPECTED_LEAN" "$HERE/replay-build-toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = "$EXPECTED_MATHLIB"
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = "$EXPECTED_DEDEKIND"
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED: inherited system Lean library path' >&2; exit 2;; esac
cd "$HERE"
WORK="$HERE/replay-build"
rm -rf "$WORK"
mkdir -p "$WORK/olean" "$WORK/logs"
printf '%s\n' "$LP" > "$WORK/lean-path.txt"
: > "$WORK/logs/compile-times.log"

compile() {
  local root="$1" src="$2" name="$3"
  printf 'START %s %s\n' "$(date -u +%FT%TZ)" "$name" >> "$WORK/logs/compile-times.log"
  if env -u LEAN_PATH LEAN_PATH="$WORK/olean:$LP" "$ELAN" run "$TC" lean \
      -j 1 --tstack=400000 -R "$root" -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
      -o "$WORK/olean/$name.olean" "$src" > "$WORK/logs/$name.log" 2>&1; then
    test -s "$WORK/olean/$name.olean"
    printf 'END %s %s\n' "$(date -u +%FT%TZ)" "$name" >> "$WORK/logs/compile-times.log"
  else
    cat "$WORK/logs/$name.log"
    return 1
  fi
}

(
  flock 9
  compile "$R49" "$R49/ClassicalAuxiliaryPoint.lean" ClassicalAuxiliaryPoint
  compile "$R49" "$R49/ClassicalAuxiliaryInput.lean" ClassicalAuxiliaryInput
  for name in DyadicIntegralKernel AwayTwoIntegralKernel AwayTwoDuality \
      AwayTwoGroupRing AwayTwoFitting LayerAwayTwo; do
    compile "$AWAY" "$AWAY/$name.lean" "$name"
  done
  compile "$DUAL" "$DUAL/FullDualFitting.lean" FullDualFitting
  compile "$R49" "$R49/CovariantSelmerFitting.lean" CovariantSelmerFitting
  compile "$R55" "$R55/FullRaySelmer.lean" FullRaySelmer
  compile "$HERE" "$HERE/OrientationBridge.lean" OrientationBridge
  compile "$HERE" "$HERE/Inspect.lean" Inspect
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock"

python3 - "$HERE" "$WORK" <<'PY'
from pathlib import Path
import re, sys
D, W = Path(sys.argv[1]), Path(sys.argv[2])
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
text = (W/'logs/Inspect.log').read_text()
rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
assert len(rows) == 15, len(rows)
for row in rows:
    got = {x.strip() for x in row.split(',')}
    assert got == allowed, got
assert 'sorryAx' not in text
assert 'declaration uses `sorry`' not in text
assert not re.search(r'\berror(?:\(|:)', text, re.I)
for name in ['OrientationBridge.lean', 'Inspect.lean']:
    source = (D/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         source, re.M), name
expected = [
 'DKSW.OrientationBridge.covariantToRaw_surjective',
 'DKSW.OrientationBridge.fitt_covariant_le_raw',
 'DKSW.OrientationBridge.thetaSharp_mem_fitt_rawSelmer_of_classical',
 'DKSW.OrientationBridge.specialization_inv_dkClassWord',
 'DKSW.OrientationBridge.inv_dkClassWord_mem_fitt_fullMinusRing_rawSelmer_of_classical',
 'DKSW.OrientationBridge.no_ringHom_awayTwo_to_padicInt_two']
for name in expected:
    assert name in text, name
print('M4_ORIENTATION_BRIDGE_REPLAY_OK: raw Selmer surjection and full-minus Fitting member; 15 standard-only axiom reports.')
PY

sha256sum OrientationBridge.lean Inspect.lean replay.sh RESULT.md \
  "$R49/ClassicalAuxiliaryPoint.lean" "$R49/ClassicalAuxiliaryInput.lean" \
  "$R49/CovariantSelmerFitting.lean" \
  "$AWAY/DyadicIntegralKernel.lean" "$AWAY/AwayTwoIntegralKernel.lean" \
  "$AWAY/AwayTwoDuality.lean" "$AWAY/AwayTwoGroupRing.lean" \
  "$AWAY/AwayTwoFitting.lean" "$AWAY/LayerAwayTwo.lean" \
  "$DUAL/FullDualFitting.lean" "$R55/FullRaySelmer.lean" \
  "$TREE/lean/New/LiteratureInputs/BrumerStarkTheta.lean" \
  "$TREE/lean/New/Congruences/FirstOrder/RibetLayerMinusIndex.lean" \
  "$TREE/lean/New/Congruences/FirstOrder/LayerThetaArtinReading.lean" \
  "$TREE/lean/New/Congruences/FirstOrder/RitterWeissMinusCoefficients.lean" \
  "$TREE/lean/New/Congruences/BrumerStark/LayerGroupRingIndex.lean" > sources.sha256
{
  printf 'TREE_revision %s\n' "$(git -C "$TREE" rev-parse HEAD)"
  printf 'REPO_revision %s\n' "$(git -C "$ROOT" rev-parse HEAD)"
  printf 'MATHLIB_revision %s\n' "$EXPECTED_MATHLIB"
  printf 'DEDEKIND_ZETA_revision %s\n' "$EXPECTED_DEDEKIND"
  printf 'LEAN_recorded_revision %s\n' "$EXPECTED_LEAN"
} > "$WORK/logs/revisions.txt"
{
  "$ELAN" run "$TC" lean --version
  cat "$WORK/logs/compile-times.log"
  printf 'M4_ORIENTATION_BRIDGE_REPLAY_OK: raw Selmer surjection and full-minus Fitting member; 15 standard-only axiom reports.\n'
} > replay.log
cat replay.log
