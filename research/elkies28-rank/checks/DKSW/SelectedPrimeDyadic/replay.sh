#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="${ELAN:-$HOME/.elan/bin/elan}"
TC=leanprover/lean4:v4.36.0

"$ELAN" run "$TC" lean --version | tee "$HERE/toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
git -C "$TREE" rev-parse HEAD > "$HERE/source-head.log"
LP="$(cd "$TREE" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED inherited Lean 4.33 path' >&2; exit 2;; esac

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

# These are the independently replayed, accepted dependency sources used by
# the cached objects. They are dependencies, not new results of this member.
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

EXTRA="$HERE:$R38:$M6:$M6/deps:$ROOT/.scratch/dk-sw-literal-assembly:$B/deps:$B/deps/merged:$B:$ROOT/.scratch/dk-sw-zbdnr-m9/review:$ROOT/.scratch/dk-sw-zbdnr-m8/review:$ROOT/.scratch/dk-sw-zbdnr-m11/review:$ROOT/.scratch/dk-sw-zbdnr-m12/review:$M5:$LP"
printf '%s' "$EXTRA" > "$HERE/lean-path.txt"

run_lean () {
  local src="$1" out="$2" log="$3"
  rm -f "$out" "$log"
  flock "$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    env LEAN_PATH="$EXTRA" "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
    -R "$HERE" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$out" "$src" > "$log" 2>&1
  test -s "$out"
  cat "$log"
}

run_lean "$HERE/SelectedPrimeDyadic.lean" \
  "$HERE/SelectedPrimeDyadic.olean" "$HERE/SelectedPrimeDyadic.log"
run_lean "$HERE/Inspect.lean" "$HERE/Inspect.olean" "$HERE/Inspect.log"

python3 - "$HERE" <<'PY'
from pathlib import Path
import re, sys
here = Path(sys.argv[1])
for name in ['SelectedPrimeDyadic.lean', 'Inspect.lean']:
    text = (here / name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         text, re.M), name
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, expected in [('SelectedPrimeDyadic', 8), ('Inspect', 4)]:
    text = (here / f'{name}.log').read_text()
    assert 'sorryAx' not in text and not re.search(r'\berror(?:\(|:)', text), name
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    assert len(rows) == expected, (name, len(rows), expected)
    for row in rows:
        got = {x.strip() for x in row.split(',')}
        assert got <= allowed, (name, got)
inspect = (here / 'Inspect.log').read_text()
for fragment in ['∃ u,', 'normalizedIntegralLift', 'hfit haw',
                 'selectedPrimeIdeal', 'IsDirichletValue']:
    assert fragment in inspect, fragment
assert 'Localization.Away (2 : ℤ)' in (here / 'SelectedPrimeDyadic.lean').read_text()
print('M5_SELECTED_PRIME_DYADIC_OK: literal normalized h₂ supplied; selected-prime unit requires only the one-real Fitting dyadic member plus haw and the retained data; 12 standard-axiom reports.')
PY

sha256sum "$HERE/SelectedPrimeDyadic.lean" "$HERE/Inspect.lean" "$HERE/replay.sh" \
  > "$HERE/Sources.sha256"
sha256sum \
  "$ROOT/research/elkies28-rank/checks/DKSW/NormalizedDualTransport/RealPlaceFullRayTransport.lean" \
  "$R40/SelectedPrimeNormalizedProducer.lean" "$R40/DyadicClassRepair.lean" \
  "$R40/DyadicIntegralLift.lean" "$R40/ActualLayerIntegralNormalization.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/NormalizedBridge/NormalizedCoefficientIdealBridge.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/RayTransport/FullRayGroupRingTransport.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/RayTransport/FullRayGroupRingPrincipal.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/RayTransport/FullRayPrincipalCorrection.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/RayTransport/IdeleIdealTransport.lean" \
  > "$HERE/DependencySources.sha256"
