#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="${ELAN:-$HOME/.elan/bin/elan}"
TC=leanprover/lean4:v4.36.0
mkdir -p "$HERE/build" "$HERE/logs"
"$ELAN" run "$TC" lean --version | tee "$HERE/logs/toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
(
  cd "$TREE"
  env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH
) > "$HERE/logs/lean-path.txt"
LP="$(cat "$HERE/logs/lean-path.txt")"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED inherited Lean 4.33 path' >&2; exit 2;; esac
cmp "$HERE/src/ClassicalJacobiOrbit.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/ClassicalJacobi/ClassicalJacobiOrbit.lean"
cmp "$HERE/src/ClassicalJacobiLayer.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/ClassicalJacobi/ClassicalJacobiLayer.lean"
: > "$HERE/logs/Replay.log"
run_lean () {
  local name="$1"
  echo "CLEAN REBUILD $name" | tee -a "$HERE/logs/Replay.log"
  rm -f "$HERE/build/$name.olean" "$HERE/logs/$name.replay.log"
  flock "$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" \
    "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
    -R "$HERE/src" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/$name.olean" "$HERE/src/$name.lean" \
    > "$HERE/logs/$name.replay.log" 2>&1 || {
      status=$?; cat "$HERE/logs/$name.replay.log" | tee -a "$HERE/logs/Replay.log"; exit "$status"; }
  test -s "$HERE/build/$name.olean"
  cat "$HERE/logs/$name.replay.log" | tee -a "$HERE/logs/Replay.log"
}
for name in ClassicalJacobiOrbit ClassicalJacobiLayer JacobiLayerSelectedValuation \
    JacobiLayerDegreeOne JacobiCoefficientControl Inspect; do
  run_lean "$name"
done
python3 - "$HERE" <<'PY' | tee -a "$HERE/logs/Replay.log"
from pathlib import Path
import re, sys
here = Path(sys.argv[1])
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected = {
    'ClassicalJacobiOrbit': 2,
    'ClassicalJacobiLayer': 5,
    'JacobiLayerSelectedValuation': 4,
    'JacobiLayerDegreeOne': 2,
    'JacobiCoefficientControl': 3,
    'Inspect': 7,
}
for source in (here / 'src').glob('*.lean'):
    text = source.read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         text, re.M), source
for name, count in expected.items():
    text = (here / 'logs' / f'{name}.replay.log').read_text()
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    assert len(rows) == count, (name, len(rows), count)
    for row in rows:
        got = {x.strip() for x in row.split(',')}
        assert got <= allowed, (name, got)
    assert 'sorryAx' not in text, name
    assert not re.search(r'\berror(?:\(|:)', text), name
inspect = (here / 'logs' / 'Inspect.replay.log').read_text()
for fragment in ['∃ u', 'ramificationIdx', 'inertiaDeg', 'floorDiff',
                 'jacobiLayerUnit', 'layerField']:
    assert fragment in inspect, fragment
print('M3_REPLAY_OK: 23 standard-only axiom reports; actual general-E Jacobi-layer unit orders and degree-one modulus arithmetic.')
PY
sha256sum "$HERE/src/"*.lean "$HERE/replay.sh" > "$HERE/Sources.sha256"
