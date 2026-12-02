#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
R47="$ROOT/.ultramath/smx5q390f/m5"
R48="$ROOT/.ultramath/smx5q390f/m4"
R52="$ROOT/research/elkies28-rank/checks/DKSW/SelectedPrimeAwayTwo"
R54="$ROOT/.ultramath/smx5td7ba/m5/build"
S5="$HERE/step5deps"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0

# First rebuild the complete raw-Selmer bridge and its fifteen axiom reports.
bash "$HERE/replay.sh"

R38="$ROOT/.scratch/dk-sw-smx5n7aeg-m8-review/replay-build/build"
M6="$ROOT/.scratch/dk-sw-smx5n7aeg-m6-review/work"
R40="$ROOT/research/elkies28-rank/checks/DKSW/SelectedPrimeNormalizedProducer/work"
B="$ROOT/.scratch/dk-sw-smx5gtn16-m8-review"
M5="$ROOT/.scratch/dk-sw-m5-independent"
for obj in "$R38/RealPlaceFullRayTransport.olean" \
    "$M6/SelectedPrimeNormalizedProducer.olean" "$M6/DyadicClassRepair.olean" \
    "$M6/DyadicIntegralLift.olean" "$M6/ActualLayerIntegralNormalization.olean" \
    "$B/NormalizedCoefficientIdealBridge.olean" \
    "$M5/FullRayGroupRingPrincipal.olean"; do
  test -s "$obj"
done
for f in MinusGroupRingBasis.lean DyadicIntegralLift.lean \
    ActualLayerIntegralNormalization.lean DyadicClassRepair.lean \
    SelectedPrimeNormalizedProducer.lean; do
  cmp "$M6/$f" "$R40/$f"
done
for f in DyadicIntegralKernel.lean AwayTwoIntegralKernel.lean DyadicMinusIntegral.lean; do
  cmp "$M6/deps/$f" "$R40/deps/$f"
done
cmp "$B/NormalizedCoefficientIdealBridge.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/NormalizedBridge/NormalizedCoefficientIdealBridge.lean"
for f in FullRayGroupRingTransport.lean FullRayGroupRingPrincipal.lean \
    FullRayPrincipalCorrection.lean IdeleIdealTransport.lean; do
  cmp "$M5/$f" "$ROOT/research/elkies28-rank/checks/DKSW/RayTransport/$f"
done

cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
cd "$HERE"
R47PATH="$(cat "$R47/lean-path.txt")"
WORK="$HERE/replay-away2-build"
rm -rf "$WORK"
mkdir -p "$WORK/olean" "$WORK/logs"
EXTRA="$WORK/olean:$HERE/replay-build/olean:$R54:$R47PATH:$LP"
printf '%s\n' "$EXTRA" > "$WORK/lean-path.txt"
: > "$WORK/logs/compile-times.log"

compile() {
  local root="$1" src="$2" name="$3"
  printf 'START %s %s\n' "$(date -u +%FT%TZ)" "$name" >> "$WORK/logs/compile-times.log"
  if env -u LEAN_PATH LEAN_PATH="$EXTRA" "$ELAN" run "$TC" lean \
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
  compile "$R48" "$R48/MinusInvolution.lean" MinusInvolution
  compile "$R48" "$R48/LayerFullDualFitting.lean" LayerFullDualFitting
  compile "$R47" "$R47/SelectedPrimeDyadic.lean" SelectedPrimeDyadic
  compile "$R52" "$R52/SelectedPrimeAwayTwo.lean" SelectedPrimeAwayTwo
  compile "$S5" "$S5/InfiniteRoster.lean" InfiniteRoster
  compile "$S5" "$S5/PlaceTransport.lean" PlaceTransport
  compile "$S5" "$S5/FullyMarkedOneReal.lean" FullyMarkedOneReal
  compile "$S5" "$S5/DyadicNormalization.lean" DyadicNormalization
  compile "$S5" "$S5/EmptyFiniteNormalization.lean" EmptyFiniteNormalization
  compile "$HERE" "$HERE/AwayTwoNormalizedBridge.lean" AwayTwoNormalizedBridge
  compile "$HERE" "$HERE/InspectAwayTwo.lean" InspectAwayTwo
  compile "$HERE" "$HERE/InspectStep5Join.lean" InspectStep5Join
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock"

python3 - "$HERE" "$WORK" <<'PY'
from pathlib import Path
import re, sys
D, W = Path(sys.argv[1]), Path(sys.argv[2])
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
texts = [(D/'replay-build/logs/Inspect.log').read_text(),
         (W/'logs/InspectAwayTwo.log').read_text(),
         (W/'logs/InspectStep5Join.log').read_text()]
for text, expected in zip(texts, [15, 3, 3]):
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    assert len(rows) == expected, (len(rows), expected)
    for row in rows:
        got = {x.strip() for x in row.split(',')}
        assert got == allowed, got
    assert 'sorryAx' not in text
    assert 'declaration uses `sorry`' not in text
    assert not re.search(r'\berror(?:\(|:)', text, re.I)
for name in ['OrientationBridge.lean', 'AwayTwoNormalizedBridge.lean',
             'Inspect.lean', 'InspectAwayTwo.lean', 'InspectStep5Join.lean']:
    source = (D/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         source, re.M), name
sig = texts[1] + texts[2]
for fragment in ['mem_fitt_awayTwo_rawSelmer_of_integral',
                 'one_tmul_fullRayClass_of_integral_rawSelmer',
                 'normalizedIntegralLift_one_tmul_awayTwo_of_integral_rawSelmer',
                 'oneRealNormalizedDatum_of_step5',
                 'exists_normalized_fitt_of_oneRealNormalizedDatum',
                 'normalizedIntegralLift_one_tmul_awayTwo_of_oneRealNormalizedDatum',
                 'normalizedIntegralLift', 'Localization.Away']:
    assert fragment in sig, fragment
print('M4_AWAY_TWO_NORMALIZED_REPLAY_OK: exact Away(2), selected haw, and Step 5 normalized hfit; 21 standard-only reports.')
PY

sha256sum OrientationBridge.lean Inspect.lean AwayTwoNormalizedBridge.lean InspectAwayTwo.lean \
  replay.sh replay-away2.sh RESULT.md AWAYTWO.md \
  "$S5/InfiniteRoster.lean" "$S5/PlaceTransport.lean" "$S5/FullyMarkedOneReal.lean" \
  "$S5/DyadicNormalization.lean" "$S5/EmptyFiniteNormalization.lean" \
  InspectStep5Join.lean \
  "$R48/MinusInvolution.lean" "$R48/LayerFullDualFitting.lean" \
  "$R47/SelectedPrimeDyadic.lean" "$R52/SelectedPrimeAwayTwo.lean" \
  "$R40/DyadicIntegralLift.lean" "$R40/ActualLayerIntegralNormalization.lean" \
  "$R40/DyadicClassRepair.lean" "$R40/SelectedPrimeNormalizedProducer.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/NormalizedDualTransport/RealPlaceFullRayTransport.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/NormalizedBridge/NormalizedCoefficientIdealBridge.lean" \
  > sources-away2.sha256
cat sources.sha256 >> sources-away2.sha256
{
  "$ELAN" run "$TC" lean --version
  cat "$WORK/logs/compile-times.log"
  printf 'M4_AWAY_TWO_NORMALIZED_REPLAY_OK: exact Away(2), selected haw, and Step 5 normalized hfit; 21 standard-only reports.\n'
} > replay-away2.log
cat replay-away2.log
