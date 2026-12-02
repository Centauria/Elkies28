#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
AWAY="$ROOT/research/elkies28-rank/checks/DKSW/AwayTwo"
R48="$ROOT/.ultramath/smx5q390f/m4"
R47="$ROOT/.ultramath/smx5q390f/m5"
ELAN="${ELAN:-$HOME/.elan/bin/elan}"
TC=leanprover/lean4:v4.36.0

"$ELAN" run "$TC" lean --version
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED: wrong inherited Lean path' >&2; exit 2;; esac
cd "$HERE"
R47PATH="$(cat "$R47/lean-path.txt")"
# R47's upstream independently replayed R32/R40/transport caches are reused;
# R48 and R47 themselves are rebuilt below into this replay's own build tree.
EXTRA="$HERE/replay-build/build:$R47PATH:$LP"
printf '%s\n' "$EXTRA" > replay-lean-path.txt

WORK="$HERE/replay-build"
rm -rf "$WORK"
mkdir -p "$WORK/build" "$WORK/logs"
: > "$WORK/logs/compile-times.log"

compile() {
  local root="$1" src="$2" name="$3"
  (flock 9
    printf 'started %s %s\n' "$(date -u +%FT%TZ)" "$name" >> "$WORK/logs/compile-times.log"
    env -u LEAN_PATH LEAN_PATH="$EXTRA" \
      "$ELAN" run "$TC" lean -j 1 --tstack=400000 -R "$root" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
      -o "$WORK/build/$name.olean" "$src"
    test -s "$WORK/build/$name.olean"
    printf 'finished %s %s\n' "$(date -u +%FT%TZ)" "$name" \
      >> "$WORK/logs/compile-times.log"
  ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    > "$WORK/logs/$name.log" 2>&1 || {
      cat "$WORK/logs/$name.log"; exit 1; }
  cat "$WORK/logs/$name.log"
}

# Accepted R23/AwayTwo dependencies of R48: rebuilt, not claimed as new.
for name in DyadicIntegralKernel AwayTwoIntegralKernel AwayTwoDuality \
    AwayTwoGroupRing AwayTwoFitting LayerAwayTwo; do
  compile "$AWAY" "$AWAY/$name.lean" "$name"
done
# Accepted R48 modules: rebuilt, not claimed as new except where consumed.
for name in FullDualFitting MinusInvolution LayerFullDualFitting; do
  compile "$R48" "$R48/$name.lean" "$name"
done
# Accepted R47 module: rebuilt. Its upstream caches are listed in RESULT.md.
compile "$R47" "$R47/SelectedPrimeDyadic.lean" SelectedPrimeDyadic

compile "$HERE" "$HERE/SelectedPrimeAwayTwo.lean" SelectedPrimeAwayTwo
compile "$HERE" "$HERE/Inspect.lean" Inspect

python3 - "$HERE" "$WORK" <<'PY'
from pathlib import Path
import re, sys
D, W = Path(sys.argv[1]), Path(sys.argv[2])
allowed = {'propext', 'Classical.choice', 'Quot.sound'}

def audit(name, expected=None):
    text = (W/'logs'/f'{name}.log').read_text()
    assert 'sorryAx' not in text and 'declaration uses sorry' not in text, name
    assert not re.search(r'\berror(?:\(|:)', text, re.I), name
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    if expected is not None:
        assert len(rows) == expected, (name, len(rows), expected)
    for row in rows:
        got = {a.strip() for a in row.split(',')}
        assert got <= allowed, (name, got)
    return len(rows)

retained = {'DyadicIntegralKernel': 4, 'AwayTwoIntegralKernel': 2,
            'AwayTwoDuality': 5, 'AwayTwoGroupRing': 6,
            'AwayTwoFitting': 3, 'LayerAwayTwo': 6,
            'SelectedPrimeDyadic': 8, 'SelectedPrimeAwayTwo': 5,
            'Inspect': 8}
counts = {name: audit(name, n) for name, n in retained.items()}
for name in ['FullDualFitting', 'MinusInvolution', 'LayerFullDualFitting']:
    audit(name, 0)
for name in ['SelectedPrimeAwayTwo.lean', 'Inspect.lean']:
    text = (D/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         text, re.M), name
sig = (W/'logs'/'Inspect.log').read_text()
assert 'sorry' not in sig.lower()
for fragment in ['normalizedIntegralLift', 'selectedPrimeIdeal',
                 'Localization.Away 2', 'fullRayClassRepresentation']:
    assert fragment in sig, fragment
print('M4_SELECTED_PRIME_AWAY_TWO_REPLAY_OK:', counts,
      'standard axioms only; R48 and R47 rebuilt; upstream caches reused as documented.')
PY

sha256sum "$HERE/SelectedPrimeAwayTwo.lean" "$HERE/Inspect.lean" "$HERE/replay.sh" \
  > "$HERE/sources.sha256"
sha256sum "$AWAY/DyadicIntegralKernel.lean" "$AWAY/AwayTwoIntegralKernel.lean" \
  "$AWAY/AwayTwoDuality.lean" "$AWAY/AwayTwoGroupRing.lean" \
  "$AWAY/AwayTwoFitting.lean" "$AWAY/LayerAwayTwo.lean" \
  "$R48/FullDualFitting.lean" "$R48/MinusInvolution.lean" \
  "$R48/LayerFullDualFitting.lean" "$R47/SelectedPrimeDyadic.lean" \
  >> "$HERE/sources.sha256"
{
  printf 'TREE_revision %s\n' "$(git -C "$TREE" rev-parse HEAD)"
  printf 'REPO_revision %s\n' "$(git -C "$ROOT" rev-parse HEAD)"
} >> "$HERE/sources.sha256"
cat "$HERE/sources.sha256"
