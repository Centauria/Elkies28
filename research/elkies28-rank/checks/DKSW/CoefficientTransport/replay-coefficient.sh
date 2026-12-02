#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
BC="$HERE/build-coefficient"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *":/opt/mathlib/"*|*":/opt/lean/"*)
    printf 'REFUSED: inherited system Lean library path\n' >&2
    exit 1 ;;
esac
cd "$HERE"
rm -rf "$BC"
mkdir -p "$BC"
"$ELAN" run "$TC" lean --version > "$BC/toolchain.log"
{
  git -C "$ROOT" rev-parse HEAD
  git -C "$TREE" rev-parse HEAD
  git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD
  git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD
} > "$BC/revisions.txt"
printf '%s' "$LP" > "$BC/lean-path.txt"
(
  flock 9
  for module in CoefficientBasis CoefficientCoinduction MinusCoinduction InspectCoefficient; do
    printf '\n===== CLEAN COEFFICIENT MODULE: %s =====\n' "$module"
    env -u LEAN_PATH LEAN_PATH="$BC:$LP" "$ELAN" run "$TC" lean \
      -j 1 --tstack=400000 -R "$TREE/lean" -R "$HERE" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
      -o "$BC/$module.olean" "$HERE/$module.lean"
    test -s "$BC/$module.olean"
  done
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$BC/replay.log" 2>&1 || {
  status=$?
  cat "$BC/replay.log"
  exit "$status"
}
python3 - "$HERE" "$BC" <<'PY'
from pathlib import Path
import re
import sys
D = Path(sys.argv[1])
text = (Path(sys.argv[2]) / 'replay.log').read_text()
expected = [
 'UnitFrobeniusBasis.dualCoinductionEquiv',
 'UnitFrobeniusBasis.dualCoinductionEquiv_naturality',
 'groupRingDualCoinductionEquiv',
 'minus_mk_single_eq_sign_smul_basis',
 'minusGroupRingUnitBasis',
 'minusGroupRingDualCoinductionEquiv']
for name in expected:
    assert name in text, name
rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
assert len(rows) == 15, len(rows)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
assert all({x.strip() for x in row.split(',')} <= allowed for row in rows), rows
assert 'sorryAx' not in text
assert not re.search(r'\berror(?:\(|:)', text, re.I)
for rel in ['CoefficientBasis.lean', 'CoefficientCoinduction.lean',
            'MinusCoinduction.lean', 'InspectCoefficient.lean']:
    source = (D / rel).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         source, re.M), rel
print('M2_GROUP_RING_AND_MINUS_DUAL_DICTIONARY_REPLAY_OK: 15 standard-axiom reports.')
PY
cat "$BC/replay.log"
{
  cd "$HERE"
  sha256sum CoefficientBasis.lean CoefficientCoinduction.lean MinusCoinduction.lean \
    InspectCoefficient.lean replay-coefficient.sh COEFFICIENT_RESULT.md \
    "$TREE/lean/Lib/General/Algebra/FittingIdealDual.lean" \
    "$TREE/lean/Lib/General/Algebra/FittingIdealLatticeDual.lean" \
    "$TREE/lean/New/Congruences/BrumerStark/CharacterGroupRing.lean" \
    "$TREE/lean/New/Congruences/BrumerStark/PadicNormIndexH5.lean"
} > "$HERE/CoefficientSources.sha256"
cat "$HERE/CoefficientSources.sha256"
