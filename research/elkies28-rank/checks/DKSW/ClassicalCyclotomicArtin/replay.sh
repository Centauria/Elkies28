#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
CJ="$ROOT/research/elkies28-rank/checks/DKSW/ClassicalJacobi"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT="$HERE/replay-build"
mkdir -p "$OUT"
rm -f "$OUT"/*.olean "$OUT"/*.log
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *':/opt/mathlib/'*|*':/opt/lean/'*)
    echo 'REFUSED inherited Lean 4.33 library path' >&2; exit 1;;
esac
: > "$HERE/Replay.log"
"$ELAN" run "$TC" lean --version | tee "$HERE/Toolchain.log"

build_one () {
  local name="$1" root="$2" source="$3"
  echo "REBUILD $name" | tee -a "$HERE/Replay.log"
  (flock 9; env -u LEAN_PATH LEAN_PATH="$OUT:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$root" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$OUT/$name.olean" "$source") \
    9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/$name.log" 2>&1 || {
      status=$?; cat "$OUT/$name.log" | tee -a "$HERE/Replay.log"; exit "$status"; }
  test -s "$OUT/$name.olean"
  cat "$OUT/$name.log" | tee -a "$HERE/Replay.log"
}

build_one ClassicalAbelBoundary "$CJ" "$CJ/ClassicalAbelBoundary.lean"
build_one ClassicalSawtooth "$CJ" "$CJ/ClassicalSawtooth.lean"
build_one ClassicalFloorDiff "$CJ" "$CJ/ClassicalFloorDiff.lean"
build_one ClassicalDirichletZero "$CJ" "$CJ/ClassicalDirichletZero.lean"
build_one DirichletAbel "$CJ" "$CJ/DirichletAbel.lean"
build_one ClassicalSinZetaJoin "$CJ" "$CJ/ClassicalSinZetaJoin.lean"
build_one ClassicalCyclotomicArtin "$HERE" "$HERE/ClassicalCyclotomicArtin.lean"
build_one ClassicalCyclotomicArtinZero "$HERE" "$HERE/ClassicalCyclotomicArtinZero.lean"
build_one ClassicalCyclotomicArtinBernoulli "$HERE" "$HERE/ClassicalCyclotomicArtinBernoulli.lean"
build_one Inspect "$HERE" "$HERE/Inspect.lean"

python3 - "$OUT" "$HERE" <<'PY' | tee -a "$HERE/Replay.log"
from pathlib import Path
import re, sys
out, here = map(Path, sys.argv[1:])
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected = {
    'ClassicalAbelBoundary': 2,
    'ClassicalSawtooth': 3,
    'ClassicalFloorDiff': 8,
    'ClassicalDirichletZero': 7,
    'DirichletAbel': 4,
    'ClassicalSinZetaJoin': 3,
    'ClassicalCyclotomicArtin': 0,
    'ClassicalCyclotomicArtinZero': 3,
    'ClassicalCyclotomicArtinBernoulli': 3,
    'Inspect': 14,
}
for name, count in expected.items():
    text = (out / (name + '.log')).read_text()
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    assert len(rows) == count, (name, len(rows), count)
    for row in rows:
        assert {x.strip() for x in row.split(',')} <= allowed, (name, row)
    assert not re.search(r'sorryAx|\berror(?:\(|:)', text, re.I), name
for name in [
    'ClassicalCyclotomicArtin.lean',
    'ClassicalCyclotomicArtinZero.lean',
    'ClassicalCyclotomicArtinBernoulli.lean',
    'Inspect.lean',
]:
    text = (here / name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b', text, re.M), name
print('M8_REPLAY_OK: 47 standard-axiom reports, including 20 for the new cyclotomic Artin development.')
PY
sha256sum \
  "$CJ/ClassicalAbelBoundary.lean" \
  "$CJ/ClassicalSawtooth.lean" \
  "$CJ/ClassicalFloorDiff.lean" \
  "$CJ/ClassicalDirichletZero.lean" \
  "$CJ/DirichletAbel.lean" \
  "$CJ/ClassicalSinZetaJoin.lean" \
  "$HERE/ClassicalCyclotomicArtin.lean" \
  "$HERE/ClassicalCyclotomicArtinZero.lean" \
  "$HERE/ClassicalCyclotomicArtinBernoulli.lean" \
  "$HERE/Inspect.lean" > "$HERE/ReplaySources.sha256"
