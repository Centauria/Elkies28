#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
mkdir -p "$HERE/build"
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *':/opt/mathlib/'*|*':/opt/lean/'*)
    echo 'REFUSED inherited Lean 4.33 library path' >&2; exit 1;;
esac
cd "$HERE"
: > Independent.replay.log
for name in ClassicalFloorDiff ClassicalAbelBoundary ClassicalSawtooth; do
  echo "REBUILD $name" | tee -a Independent.replay.log
  rm -f "build/$name.olean"
  (flock 9; env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "build/$name.olean" "$name.lean") \
    9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$name.review.log" 2>&1 || {
      status=$?; cat "$name.review.log" | tee -a Independent.replay.log; exit "$status"; }
  test -s "build/$name.olean"
  cat "$name.review.log" | tee -a Independent.replay.log
done
python3 - <<'PY' | tee -a Independent.replay.log
from pathlib import Path
import re
allowed={'propext','Classical.choice','Quot.sound'}
expected={'ClassicalFloorDiff':8,'ClassicalAbelBoundary':2,'ClassicalSawtooth':3}
for name, count in expected.items():
    text=Path(name+'.review.log').read_text()
    rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
    assert len(rows)==count,(name,len(rows),count)
    for row in rows:
        assert {x.strip() for x in row.split(',')} <= allowed,(name,row)
    assert not re.search(r'sorryAx|\berror(?:\(|:)',text,re.I),name
    source=Path(name+'.lean').read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',source,re.M),name
print('SMX5GTN16_M5_REPLAY_OK: three classical modules; 13 standard-axiom declarations.')
PY
sha256sum ClassicalFloorDiff.lean ClassicalAbelBoundary.lean ClassicalSawtooth.lean > AnalysisSources.sha256
