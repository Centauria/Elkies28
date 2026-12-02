#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="${ELAN:-$HOME/.elan/bin/elan}"
TC=leanprover/lean4:v4.36.0
OUT="$HERE/build"
LOGS="$HERE/logs"
M5="$ROOT/.ultramath/smx62h1pg/m5"
M5R="$ROOT/.scratch/dk-sw-smx62h1pg-m5-review"
M6R="$ROOT/.scratch/dk-sw-smx62h1pg-m6-review"
R51="$ROOT/.scratch/dk-sw-smx5td7ba-m2-review"
mkdir -p "$OUT" "$LOGS"

# Check the retained large orbit/analytic inputs without rebuilding their
# entire dependency closure.  GeneralFComparison itself is rebuilt below from
# the byte-identical private copy in deps/.
test -s "$M5/build/LayerOrbitReading.olean"
test -s "$M5/build/SmoothedJacobiLayer.olean"
test -s "$M6R/build/ClassicalLayerEuler.olean"
test -s "$R51/replay-build/ClassicalSmoothingAnalytic.olean"
rg -q 'M5_ORBIT_REPLAY_OK: 2 new modules; 19 standard-only axiom reports' "$M5/OrbitReplay.log"
sha256sum -c "$M5/OrbitSources.sha256" > "$LOGS/orbit-source-check.log"
cmp "$ROOT/.ultramath/smx6716l4/m1/GeneralFComparison.lean" \
  "$HERE/deps/GeneralFComparison.lean"

LP="$(cd "$TREE" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED inherited Lean 4.33 path' >&2; exit 2;; esac
printf '%s\n' "$LP" > "$LOGS/lean-path.txt"
"$ELAN" run "$TC" lean --version > "$LOGS/toolchain.log"
{
  echo "source_tree=$TREE"
  echo "source_git=$(git -C "$TREE" rev-parse HEAD)"
  test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
    fc4f59e577feb1a4956671bc04ac18aaaf8cd842
  echo "mathlib=fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
  test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
    15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
  echo "dedekind_zeta=15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4"
  echo "orbit_replay=$M5/OrbitReplay.log"
} > "$LOGS/revisions.log"

: > "$HERE/Replay.log"
run_lean () {
  local name="$1"
  local src="$2"
  echo "CLEAN REBUILD $name" | tee -a "$HERE/Replay.log"
  rm -f "$OUT/$name.olean" "$LOGS/$name.replay.log" "$LOGS/$name.time"
  (flock 9; /usr/bin/time -f 'ELAPSED %e s' -o "$LOGS/$name.time" \
    env -u LEAN_PATH \
    LEAN_PATH="$OUT:$M5/build:$M5R/build:$M6R/build:$R51/replay-build:$LP" \
    "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
    -R "$HERE/deps" -R "$HERE" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$OUT/$name.olean" "$src") \
    9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    > "$LOGS/$name.replay.log" 2>&1 || {
      status=$?; cat "$LOGS/$name.replay.log" | tee -a "$HERE/Replay.log"; exit "$status"; }
  test -s "$OUT/$name.olean"
  cat "$LOGS/$name.time" | tee -a "$HERE/Replay.log"
  cat "$LOGS/$name.replay.log" >> "$HERE/Replay.log"
}
run_lean GeneralFComparison "$HERE/deps/GeneralFComparison.lean"
run_lean LayerPullbackComparison "$HERE/LayerPullbackComparison.lean"
run_lean LayerOrbitCharacterReading "$HERE/LayerOrbitCharacterReading.lean"
run_lean Inspect "$HERE/Inspect.lean"

python3 - "$HERE" <<'PY' | tee -a "$HERE/Replay.log"
from pathlib import Path
import re, sys, hashlib, os
here = Path(sys.argv[1])
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected = {'GeneralFComparison': 16, 'LayerPullbackComparison': 8,
            'LayerOrbitCharacterReading': 1, 'Inspect': 7}
new_expected = {'LayerPullbackComparison': 8, 'LayerOrbitCharacterReading': 1,
                'Inspect': 7}
for name, count in expected.items():
    source = (here/('deps' if name == 'GeneralFComparison' else '')/f'{name}.lean').read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         source, re.M), name
    text = (here/'logs'/f'{name}.replay.log').read_text()
    rows = re.findall(r"depends on axioms: \[(.*?)\]", text, re.S)
    assert len(rows) == count, (name, len(rows), count)
    for row in rows:
        got = {x.strip() for x in row.split(',')}
        assert got <= allowed, (name, got)
    assert 'sorryAx' not in text, name
    assert not re.search(r'\berror(?:\(|:)', text), name
inspect = (here/'logs'/'Inspect.replay.log').read_text()
for fragment in ['pullbackQZChar', 'layerPlusSubgroup',
                 'finite_natCast_mem', 'inertiaDeg',
                 'layerEulerReading', 'sum_layerCharacter_orbit',
                 'cyclotomicDirichletCharacter', 'maximalRealSubfield']:
    assert fragment in inspect, fragment
core_source = (here/'LayerPullbackComparison.lean').read_text()
assert 'restrictQZChar' in core_source
assert 'finite_below_preimage' in core_source
n = sum(new_expected.values())
print(f'M5_GENERAL_F_REPLAY_OK: 4 modules; {n} new standard-only axiom reports; '
      '32 reports including the unchanged dependency; seven expanded signatures.')
files = [here/'LayerPullbackComparison.lean', here/'LayerOrbitCharacterReading.lean',
         here/'Inspect.lean', here/'RESULT.md', here/'replay.sh', here/'deps'/'GeneralFComparison.lean',
         here/'logs'/'GeneralFComparison.replay.log',
         here/'logs'/'LayerPullbackComparison.replay.log',
         here/'logs'/'LayerOrbitCharacterReading.replay.log',
         here/'logs'/'Inspect.replay.log', here/'logs'/'revisions.log',
         here/'logs'/'toolchain.log', here/'logs'/'orbit-source-check.log']
lines = []
for p in files:
    assert p.is_file(), p
    lines.append(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(here)}')
objects = [here/'build'/f'{x}.olean' for x in expected]
objects += [Path(os.environ['ROOT']) / '.ultramath' / 'smx62h1pg' / 'm5' / 'build' / 'LayerOrbitReading.olean']
for p in objects:
    assert p.is_file(), p
    lines.append(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  OBJECT {p}')
(here/'NewResults.sha256').write_text('\n'.join(lines)+'\n')
PY
