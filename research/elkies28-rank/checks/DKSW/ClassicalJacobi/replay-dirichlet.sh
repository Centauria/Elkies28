#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
CJ="$ROOT/research/elkies28-rank/checks/DKSW/ClassicalJacobi"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *':/opt/mathlib/'*|*':/opt/lean/'*)
    echo 'REFUSED inherited Lean 4.33 library path' >&2; exit 1;;
esac
mkdir -p "$HERE/build"
cd "$HERE"
: > Build.log
for spec in \
  "ClassicalFloorDiff|$CJ|$CJ/ClassicalFloorDiff.lean" \
  "ClassicalDirichletZero|$HERE|$HERE/ClassicalDirichletZero.lean"; do
  IFS='|' read -r name dir src <<< "$spec"
  echo "REBUILD $name" | tee -a Build.log
  rm -f "build/$name.olean"
  (flock 9; env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$dir" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "build/$name.olean" "$src") \
    9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    > "$name.replay.log" 2>&1 || {
      status=$?; cat "$name.replay.log" | tee -a Build.log; exit "$status"; }
  test -s "build/$name.olean"
  cat "$name.replay.log" | tee -a Build.log
done
export CJ_SOURCE="$CJ/ClassicalFloorDiff.lean"
python3 - <<'PY' | tee -a Build.log
from pathlib import Path
import re
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected = {'ClassicalFloorDiff': 8, 'ClassicalDirichletZero': 7}
for name, count in expected.items():
    log = Path(name + '.replay.log').read_text()
    rows = re.findall(r'depends on axioms: \[(.*?)\]', log, re.S)
    assert len(rows) == count, (name, len(rows), count)
    for row in rows:
        assert {x.strip() for x in row.split(',')} <= allowed, (name, row)
    assert 'sorryAx' not in log and not re.search(r'\berror(?:\(|:)', log, re.I), name
    source_name = name + '.lean'
    source = (Path(source_name) if name == 'ClassicalDirichletZero' else
              Path(__import__('os').environ['CJ_SOURCE'])).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         source, re.M), name
print('M4_CLASSICAL_ZERO_REPLAY_OK: 15 checked reports; 7 new standard-axiom declarations.')
PY
sha256sum ClassicalDirichletZero.lean "$CJ/ClassicalFloorDiff.lean" > Sources.sha256
