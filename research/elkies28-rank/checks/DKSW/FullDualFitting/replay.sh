#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
AWAY="$ROOT/research/elkies28-rank/checks/DKSW/AwayTwo"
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
printf '%s\n' "$LP" > replay-lean-path.txt

WORK="$HERE/replay-build"
rm -rf "$WORK"
mkdir -p "$WORK/build" "$WORK/logs"
: > "$WORK/logs/compile-times.log"

compile() {
  local root="$1" src="$2" name="$3"
  (flock 9
    printf 'started %s %s\n' "$(date -u +%FT%TZ)" "$name" >> "$WORK/logs/compile-times.log"
    env -u LEAN_PATH LEAN_PATH="$WORK/build:$LP" \
      "$ELAN" run "$TC" lean -j 1 --tstack=400000 -R "$root" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
      -o "$WORK/build/$name.olean" "$src"
    printf 'finished %s %s\n' "$(date -u +%FT%TZ)" "$name" \
      >> "$WORK/logs/compile-times.log"
  ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    > "$WORK/logs/$name.log" 2>&1 || {
      cat "$WORK/logs/$name.log"; exit 1; }
  test -s "$WORK/build/$name.olean"
  cat "$WORK/logs/$name.log"
}

# Retained R23 sources: rebuilt, but not counted as new work.
for name in DyadicIntegralKernel AwayTwoIntegralKernel AwayTwoDuality \
    AwayTwoGroupRing AwayTwoFitting LayerAwayTwo; do
  compile "$AWAY" "$AWAY/$name.lean" "$name"
done

compile "$HERE" "$HERE/FullDualFitting.lean" FullDualFitting
compile "$HERE" "$HERE/MinusInvolution.lean" MinusInvolution
compile "$HERE" "$HERE/LayerFullDualFitting.lean" LayerFullDualFitting
compile "$HERE" "$HERE/Inspect.lean" Inspect

python3 - "$HERE" "$WORK" <<'PY'
from pathlib import Path
import re, sys
D, W = Path(sys.argv[1]), Path(sys.argv[2])
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
retained = {'DyadicIntegralKernel': 4, 'AwayTwoIntegralKernel': 2,
            'AwayTwoDuality': 5, 'AwayTwoGroupRing': 6,
            'AwayTwoFitting': 3, 'LayerAwayTwo': 6}
new = ['FullDualFitting', 'MinusInvolution', 'LayerFullDualFitting']

def audit_text(name, text, expected=None):
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    if expected is not None:
        assert len(rows) == expected, (name, len(rows), expected)
    for row in rows:
        got = {a.strip() for a in row.split(',')}
        assert got <= allowed, (name, got)
    assert not re.search(r'sorryAx|declaration uses sorry|\berror(?:\(|:)', text, re.I), name
    return len(rows)

count = 0
for name, expected in retained.items():
    count += audit_text(name, (W/'logs'/f'{name}.log').read_text(), expected)
assert count == 26, count
for name in new:
    audit_text(name, (W/'logs'/f'{name}.log').read_text(), 0)
count = audit_text('Inspect', (W/'logs/Inspect.log').read_text(), 19)
assert count == 19
signature = (W/'logs/Inspect.log').read_text()
assert 'sorry' not in signature.lower()
for name in ['FullDualFitting.lean', 'MinusInvolution.lean',
             'LayerFullDualFitting.lean', 'Inspect.lean']:
    text = (D/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         text, re.M), name
print('M4_FULL_DUAL_FITTING_REPLAY_OK: 26 retained + 19 inspected reports; standard axioms only.')
PY

sha256sum FullDualFitting.lean MinusInvolution.lean LayerFullDualFitting.lean \
  Inspect.lean replay.sh "$AWAY/DyadicIntegralKernel.lean" \
  "$AWAY/AwayTwoIntegralKernel.lean" "$AWAY/AwayTwoDuality.lean" \
  "$AWAY/AwayTwoGroupRing.lean" "$AWAY/AwayTwoFitting.lean" \
  "$AWAY/LayerAwayTwo.lean" > sources.sha256
{
  printf 'TREE_revision %s\n' "$(git -C "$TREE" rev-parse HEAD)"
  printf 'REPO_revision %s\n' "$(git -C "$ROOT" rev-parse HEAD)"
} >> sources.sha256
cat sources.sha256
