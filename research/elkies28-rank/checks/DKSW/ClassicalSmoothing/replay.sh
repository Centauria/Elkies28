#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
CJ="$ROOT/research/elkies28-rank/checks/DKSW/ClassicalJacobi"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT="$HERE/replay-build"
LOGS="$HERE/replay-logs"
mkdir -p "$OUT" "$LOGS"
rm -f "$OUT"/*.olean "$LOGS"/*.log
: > "$HERE/Replay.log"
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *':/opt/mathlib/'*|*':/opt/lean/'*)
    echo 'REFUSED inherited Lean 4.33 library path' >&2; exit 1;;
esac
"$ELAN" run "$TC" lean --version | tee "$HERE/Toolchain.log"
{
  echo "source_tree=$TREE"
  git -C "$TREE" rev-parse HEAD
  python3 - "$TREE/lake-manifest.json" <<'PY'
import json,sys
for p in json.load(open(sys.argv[1]))['packages']:
    if p.get('name') in {'mathlib','dedekind_zeta'}:
        print(p['name'],p['rev'])
PY
} > "$HERE/SourceRevisions.log"
cd "$HERE"

build_one () {
  local name="$1" root="$2" source="$3"
  echo "REBUILD $name" | tee -a "$HERE/Replay.log"
  (flock 9; env -u LEAN_PATH LEAN_PATH="$OUT:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$root" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$OUT/$name.olean" "$source") \
    9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$LOGS/$name.log" 2>&1 || {
      status=$?; cat "$LOGS/$name.log" | tee -a "$HERE/Replay.log"; exit "$status"; }
  test -s "$OUT/$name.olean"
  cat "$LOGS/$name.log" | tee -a "$HERE/Replay.log"
}

build_one ClassicalJacobiOrbit "$HERE" "$HERE/ClassicalJacobiOrbit.lean"
build_one ClassicalRationalCyclotomic "$HERE" "$HERE/ClassicalRationalCyclotomic.lean"
build_one ClassicalAbelBoundary "$CJ" "$CJ/ClassicalAbelBoundary.lean"
build_one ClassicalSawtooth "$CJ" "$CJ/ClassicalSawtooth.lean"
build_one ClassicalFloorDiff "$CJ" "$CJ/ClassicalFloorDiff.lean"
build_one ClassicalDirichletZero "$CJ" "$CJ/ClassicalDirichletZero.lean"
build_one DirichletAbel "$CJ" "$CJ/DirichletAbel.lean"
build_one ClassicalSinZetaJoin "$CJ" "$CJ/ClassicalSinZetaJoin.lean"
build_one ClassicalCyclotomicArtin "$HERE" "$HERE/ClassicalCyclotomicArtin.lean"
build_one ClassicalCyclotomicArtinZero "$HERE" "$HERE/ClassicalCyclotomicArtinZero.lean"
build_one ClassicalCyclotomicArtinBernoulli "$HERE" "$HERE/ClassicalCyclotomicArtinBernoulli.lean"
build_one ClassicalSmoothing "$HERE" "$HERE/ClassicalSmoothing.lean"
build_one ClassicalSmoothingAnalytic "$HERE" "$HERE/ClassicalSmoothingAnalytic.lean"
build_one Inspect "$HERE" "$HERE/Inspect.lean"

python3 - "$LOGS" "$HERE" <<'PY' | tee -a "$HERE/Replay.log"
from pathlib import Path
import re,sys
logs,here=map(Path,sys.argv[1:])
allowed={'propext','Classical.choice','Quot.sound'}
expected={
 'ClassicalJacobiOrbit':2,
 'ClassicalRationalCyclotomic':6,
 'ClassicalAbelBoundary':2,
 'ClassicalSawtooth':3,
 'ClassicalFloorDiff':8,
 'ClassicalDirichletZero':7,
 'DirichletAbel':4,
 'ClassicalSinZetaJoin':3,
 'ClassicalCyclotomicArtin':0,
 'ClassicalCyclotomicArtinZero':3,
 'ClassicalCyclotomicArtinBernoulli':3,
 'ClassicalSmoothing':17,
 'ClassicalSmoothingAnalytic':3,
 'Inspect':0,
}
for name,count in expected.items():
    text=(logs/(name+'.log')).read_text()
    rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
    assert len(rows)==count,(name,len(rows),count)
    for row in rows:
        assert {x.strip() for x in row.split(',')} <= allowed,(name,row)
    assert not re.search(r'sorryAx|\berror(?:\(|:)',text,re.I),name
for name in ['ClassicalSmoothing.lean','ClassicalSmoothingAnalytic.lean','Inspect.lean']:
    text=(here/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',text,re.M),name
print('M2_REPLAY_OK: 14 modules; 61 standard-only axiom reports; five expanded signatures.')
PY

sha256sum \
  "$CJ/ClassicalAbelBoundary.lean" \
  "$CJ/ClassicalSawtooth.lean" \
  "$CJ/ClassicalFloorDiff.lean" \
  "$CJ/ClassicalDirichletZero.lean" \
  "$CJ/DirichletAbel.lean" \
  "$CJ/ClassicalSinZetaJoin.lean" \
  "$HERE/ClassicalJacobiOrbit.lean" \
  "$HERE/ClassicalRationalCyclotomic.lean" \
  "$HERE/ClassicalCyclotomicArtin.lean" \
  "$HERE/ClassicalCyclotomicArtinZero.lean" \
  "$HERE/ClassicalCyclotomicArtinBernoulli.lean" \
  "$HERE/ClassicalSmoothing.lean" \
  "$HERE/ClassicalSmoothingAnalytic.lean" \
  "$HERE/Inspect.lean" \
  "$HERE/replay.sh" > "$HERE/ReplaySources.sha256"
