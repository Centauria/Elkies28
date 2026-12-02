#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
WORK="$HERE/work"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
"$ELAN" run "$TC" lean --version | tee "$WORK/toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
git -C "$TREE" rev-parse HEAD | tee "$WORK/source-head.log"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
LP="$(cd "$TREE" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*) echo 'REFUSED inherited 4.33 path' >&2; exit 1;; esac
printf '%s' "$LP" > "$WORK/lake-lean-path.txt"

B="$ROOT/.scratch/dk-sw-smx5gtn16-m8-review"
EXTRA="$ROOT/.scratch/dk-sw-literal-assembly:$B/deps:$B/deps/merged:$WORK/deps:$WORK:$B:$ROOT/.scratch/dk-sw-zbdnr-m9/review:$ROOT/.scratch/dk-sw-zbdnr-m8/review:$ROOT/.scratch/dk-sw-zbdnr-m11/review:$ROOT/.scratch/dk-sw-zbdnr-m12/review:$LP"
printf '%s' "$EXTRA" > "$WORK/repair-lean-path.txt"

# Retained, byte-identical dependencies which had no standalone cached olean.
cmp "$ROOT/research/elkies28-rank/checks/DKSW/AwayTwo/DyadicIntegralKernel.lean" "$WORK/deps/DyadicIntegralKernel.lean"
cmp "$ROOT/research/elkies28-rank/checks/DKSW/AwayTwo/AwayTwoIntegralKernel.lean" "$WORK/deps/AwayTwoIntegralKernel.lean"
cmp "$ROOT/research/elkies28-rank/checks/DKSW/DyadicMinusIntegral.lean" "$WORK/deps/DyadicMinusIntegral.lean"

run_lean () {
  local root="$1" src="$2" out="$3" log="$4"
  rm -f "$out" "$log"
  flock "$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    env LEAN_PATH="$EXTRA" "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
    -R "$root" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$out" "$src" > "$log" 2>&1
  test -s "$out"
  cat "$log"
}

run_lean "$WORK" "$WORK/MinusGroupRingBasis.lean" "$WORK/MinusGroupRingBasis.olean" "$WORK/MinusGroupRingBasis.log"
run_lean "$WORK" "$WORK/DyadicIntegralLift.lean" "$WORK/DyadicIntegralLift.olean" "$WORK/DyadicIntegralLift.log"
run_lean "$WORK" "$WORK/ActualLayerIntegralNormalization.lean" "$WORK/ActualLayerIntegralNormalization.olean" "$WORK/ActualLayerIntegralNormalization.log"
run_lean "$WORK/deps" "$WORK/deps/DyadicIntegralKernel.lean" "$WORK/deps/DyadicIntegralKernel.olean" "$WORK/deps/DyadicIntegralKernel.log"
run_lean "$WORK/deps" "$WORK/deps/AwayTwoIntegralKernel.lean" "$WORK/deps/AwayTwoIntegralKernel.olean" "$WORK/deps/AwayTwoIntegralKernel.log"
run_lean "$WORK/deps" "$WORK/deps/DyadicMinusIntegral.lean" "$WORK/deps/DyadicMinusIntegral.olean" "$WORK/deps/DyadicMinusIntegral.log"
run_lean "$WORK" "$WORK/DyadicClassRepair.lean" "$WORK/DyadicClassRepair.olean" "$WORK/DyadicClassRepair.log"
run_lean "$WORK" "$WORK/SelectedPrimeNormalizedProducer.lean" "$WORK/SelectedPrimeNormalizedProducer.olean" "$WORK/SelectedPrimeNormalizedProducer.log"
run_lean "$WORK" "$WORK/InspectFinal.lean" "$WORK/InspectFinal.olean" "$WORK/InspectFinal.log"

python3 - "$HERE" <<'PY'
from pathlib import Path
import re, sys
root = Path(sys.argv[1])
work = root / 'work'
new_sources = [
    work / 'MinusGroupRingBasis.lean',
    work / 'DyadicIntegralLift.lean',
    work / 'ActualLayerIntegralNormalization.lean',
    work / 'DyadicClassRepair.lean',
    work / 'SelectedPrimeNormalizedProducer.lean',
    work / 'InspectFinal.lean',
]
for path in new_sources:
    source = path.read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b', source, re.M), path
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in ['DyadicIntegralLift', 'ActualLayerIntegralNormalization',
             'DyadicClassRepair', 'SelectedPrimeNormalizedProducer', 'InspectFinal']:
    text = (work / f'{name}.log').read_text()
    assert 'sorryAx' not in text and not re.search(r'\berror:', text), name
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    assert rows, name
    for row in rows:
        axioms = {s.strip() for s in row.split(',')}
        assert axioms <= allowed, (name, axioms)
inspect = (work / 'InspectFinal.log').read_text()
for fragment in ['∃ u,', 'normalizedIntegralLift', 'hθodd', 'h₂', 'haw']:
    assert fragment in inspect, fragment
print('M6_NORMALIZED_INTEGRAL_REPAIR_OK: new quotient-to-integral lift, same-representative h10/normalization, selected-prime unit; standard axioms only.')
PY
sha256sum \
  "$WORK/MinusGroupRingBasis.lean" "$WORK/DyadicIntegralLift.lean" \
  "$WORK/ActualLayerIntegralNormalization.lean" "$WORK/DyadicClassRepair.lean" \
  "$WORK/SelectedPrimeNormalizedProducer.lean" "$WORK/InspectFinal.lean" \
  "$WORK/deps/DyadicIntegralKernel.lean" "$WORK/deps/AwayTwoIntegralKernel.lean" \
  "$WORK/deps/DyadicMinusIntegral.lean" > "$WORK/Sources.sha256"
