#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
mkdir -p "$HERE/build"
"$ELAN" run "$TC" lean --version > "$HERE/build/toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
{
  git -C "$ROOT" rev-parse HEAD
  git -C "$TREE" rev-parse HEAD
} > "$HERE/build/revisions.txt"
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *":/opt/mathlib/"*|*":/opt/lean/"*)
    printf 'REFUSED: inherited system Lean library path\n' >&2
    exit 1 ;;
esac
printf '%s' "$LP" > "$HERE/build/lean-path.txt"
cd "$HERE"
rm -f build/DKSWLemma312.olean build/AuxiliaryLocalFiltration.olean \
  build/RamifiedLocalFiltration.olean build/Inspect.olean build/replay.log
(
  flock 9
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE/deps" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/DKSWLemma312.olean" "$HERE/deps/DKSWLemma312.lean"
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE/deps" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/AuxiliaryLocalFiltration.olean" \
    "$HERE/deps/AuxiliaryLocalFiltration.lean"
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/RamifiedLocalFiltration.olean" \
    "$HERE/RamifiedLocalFiltration.lean"
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/Inspect.olean" "$HERE/Inspect.lean"
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$HERE/build/replay.log" 2>&1 || {
  status=$?
  cat "$HERE/build/replay.log"
  exit "$status"
}
test -s build/DKSWLemma312.olean
test -s build/AuxiliaryLocalFiltration.olean
test -s build/RamifiedLocalFiltration.olean
test -s build/Inspect.olean
cat build/replay.log
python3 - "$HERE" <<'PY'
from pathlib import Path
import re
import sys
D = Path(sys.argv[1])
text = (D / 'build/replay.log').read_text()
old = [
    'ERH.DKRibet.exists_gl2_conj_of_minpoly_eq_quadratic',
    'ERH.DKRibet.exists_unramified_lowerTriangular_of_frobenius',
    'ERH.DKRibet.exists_unramified_lowerTriangular_of_minpoly',
    'ERH.DKRibet.exists_ordinary_unramified_of_minpoly',
]
new = [
    'ERH.DKRibet.exists_ramified_lowerTriangular_of_frobenius',
    'ERH.DKRibet.exists_ordinary_ramified_of_frobenius',
    'ERH.DKRibet.exists_steinberg_inertia_cocycle_of_frobenius',
]
for name in old + new:
    assert name in text, name
for name in new:
    assert text.count(name) >= 3, f'expanded signature missing: {name}'
rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
assert len(rows) == 10, len(rows)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
assert all({x.strip() for x in row.split(',')} <= allowed for row in rows), rows
assert 'sorryAx' not in text
assert not re.search(r'\berror(?:\(|:)', text, re.I)
for path in [D / 'RamifiedLocalFiltration.lean', D / 'Inspect.lean']:
    source = path.read_text()
    assert not re.search(
        r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
        source, re.M), path
print('M2_RAMIFIED_LOCAL_FILTER_REPLAY_OK: four accepted dependency reports;')
print('three new ramified/Steinberg reports plus three expanded-signature rechecks;')
print('all ten axiom reports are standard-only.')
PY
sha256sum RamifiedLocalFiltration.lean Inspect.lean replay.sh RESULT.md \
  deps/DKSWLemma312.lean deps/AuxiliaryLocalFiltration.lean > sources.sha256
cat sources.sha256
