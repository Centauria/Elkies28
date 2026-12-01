#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="${ELAN:-$HOME/.elan/bin/elan}"
TC=leanprover/lean4:v4.36.0
LOCK="$ROOT/.scratch/dk-sw-layer-36/compile.lock"
mkdir -p "$HERE/replay" "$HERE/artifacts/Lib/General/NumberTheory"
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
cd "$HERE"
"$ELAN" run "$TC" lean --version > replay/toolchain.log
# Local Lib overlay: everything is the existing build except the one added module.
BL="$TREE/.lake/build/lib/lean/Lib"
for src in "$BL"/*; do base=${src##*/}; if [ "$base" != General ]; then ln -sfn "$src" "artifacts/Lib/$base"; fi; done
for src in "$BL/General"/*; do base=${src##*/}; if [ "$base" != NumberTheory ]; then ln -sfn "$src" "artifacts/Lib/General/$base"; fi; done
for src in "$BL/General/NumberTheory"/*; do base=${src##*/}; if [ "$base" != LatticeCovolumes.olean ]; then ln -sfn "$src" "artifacts/Lib/General/NumberTheory/$base"; fi; done
# Rebuild exactly the one absent library source; its output never touches the source tree.
rm -f artifacts/Lib/General/NumberTheory/LatticeCovolumes.olean
(flock 9; env -u LEAN_PATH "$ELAN" run "$TC" lake env env LEAN_PATH="$LP" \
  lean -j 1 --tstack=400000 -R "$TREE/lean" -DautoImplicit=false \
  -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
  -Dpp.unicode.fun=true -o "$HERE/artifacts/Lib/General/NumberTheory/LatticeCovolumes.olean" \
  "$TREE/lean/Lib/General/NumberTheory/LatticeCovolumes.lean") 9>"$LOCK" \
  > replay/LatticeCovolumes.log 2>&1
for name in ClassicalJacobiOrbit ClassicalJacobiLayer ClassicalRationalCyclotomic BaseCaseRank; do
  echo "REBUILD $name"
  rm -f "$name.olean"
  (flock 9; env -u LEAN_PATH "$ELAN" run "$TC" lake env env \
    LEAN_PATH="$HERE:$HERE/artifacts:$LP" \
    lean -j 1 --tstack=400000 -R "$HERE" -DautoImplicit=false \
    -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
    -Dpp.unicode.fun=true -o "$HERE/$name.olean" "$HERE/$name.lean") 9>"$LOCK" \
    > "replay/$name.log" 2>&1
  test -s "$name.olean"
done
cat replay/ClassicalJacobiOrbit.log replay/ClassicalJacobiLayer.log \
  replay/ClassicalRationalCyclotomic.log replay/BaseCaseRank.log > replay/axioms.log
python3 - "$HERE" <<'PY'
from pathlib import Path
import re, sys
D=Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
rows=[]
for path in [D/'replay'/f'{name}.log' for name in
             ['ClassicalJacobiOrbit','ClassicalJacobiLayer',
              'ClassicalRationalCyclotomic','BaseCaseRank']]:
    text=path.read_text()
    assert 'sorryAx' not in text, path
    assert not re.search(r'\berror(?:\(|:)', text, re.I), path
    rows += [(path, x) for x in re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)]
assert len(rows)==16, len(rows)
for path,row in rows:
    got={a.strip() for a in row.split(',')}
    assert got <= allowed, (path,got)
for name in ['ClassicalJacobiOrbit.lean','ClassicalJacobiLayer.lean',
             'ClassicalRationalCyclotomic.lean','BaseCaseRank.lean']:
    text=(D/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         text,re.M), name
print('M10_REPLAY_OK: 16 axiom rows, all standard; one unchanged library module and four modules rebuilt.')
PY
sha256sum ClassicalJacobiOrbit.lean ClassicalJacobiLayer.lean \
  ClassicalRationalCyclotomic.lean BaseCaseRank.lean \
  "$TREE/lean/Lib/General/NumberTheory/LatticeCovolumes.lean" > replay/sources.sha256
