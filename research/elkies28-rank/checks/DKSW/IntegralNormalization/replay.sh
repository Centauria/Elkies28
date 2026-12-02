#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
M6="$HERE/m6deps"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
BASE="$(cat "$M6/actual-lean-path.txt")"
LP="$HERE/build:$BASE"
mkdir -p "$HERE/build"
cd "$HERE"
printf '%s\n' "$LP" > "$HERE/build/integral-lean-path.txt"
"$ELAN" run "$TC" lean --version > "$HERE/build/replay-toolchain.log"
for f in MinusGroupRingBasis DyadicIntegralLift ActualLayerIntegralNormalization; do
  test -s "$M6/$f.lean"
done
compile() {
  local srcroot="$1" file="$2" stem="$3"
  (flock 9
    env -u LEAN_PATH LEAN_PATH="$LP" "$ELAN" run "$TC" lean \
      -j 1 --tstack=400000 -R "$srcroot" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
      -o "$HERE/build/$stem.olean" "$srcroot/$file"
  ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$HERE/build/replay-$stem.log" 2>&1
  cat "$HERE/build/replay-$stem.log"
}
compile "$M6" MinusGroupRingBasis.lean MinusGroupRingBasis
compile "$M6" DyadicIntegralLift.lean DyadicIntegralLift
compile "$M6" ActualLayerIntegralNormalization.lean ActualLayerIntegralNormalization
compile "$HERE" LayerWordParity.lean LayerWordParity
compile "$HERE" IntegralNormalizationObstruction.lean IntegralNormalizationObstruction
compile "$HERE" DirichletIntegralNormalization.lean DirichletIntegralNormalization
compile "$HERE" InspectFinal.lean InspectFinal
python3 - <<'PY'
from pathlib import Path
import re
D=Path('.')
logs=[D/'build'/f'replay-{x}.log' for x in
      ['LayerWordParity','IntegralNormalizationObstruction',
       'DirichletIntegralNormalization','InspectFinal']]
allowed={'propext','Classical.choice','Quot.sound'}
count=0
for p in logs:
    text=p.read_text()
    assert not re.search(r'sorryAx|declaration uses sorry|\berror(?:\(|:)',text,re.I),p
    for row in re.findall(r'depends on axioms: \[(.*?)\]',text,re.S):
        got={x.strip() for x in row.split(',')}
        assert got <= allowed,(p,got)
        count+=1
for name in ['LayerWordParity.lean','IntegralNormalizationObstruction.lean',
             'DirichletIntegralNormalization.lean','InspectFinal.lean']:
    src=(D/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',src,re.M),name
assert count >= 11,count
(D/'build'/'replay-audit.log').write_text(
    f'M2_REPLAY_OK: {count} standard-axiom reports; sources and compiled inputs checked.\n')
PY
cat "$HERE/build/replay-audit.log"
sha256sum LayerWordParity.lean IntegralNormalizationObstruction.lean \
  DirichletIntegralNormalization.lean InspectFinal.lean RESULT.md replay.sh \
  "$M6/MinusGroupRingBasis.lean" "$M6/DyadicIntegralLift.lean" \
  "$M6/ActualLayerIntegralNormalization.lean" > Sources.sha256
cat Sources.sha256
