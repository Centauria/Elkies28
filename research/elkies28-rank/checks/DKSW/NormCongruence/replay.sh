#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
M6="$ROOT/.ultramath/smx62h1pg/m6"
CS="$ROOT/research/elkies28-rank/checks/DKSW/ClassicalSmoothing"
NDSRC="$ROOT/research/elkies28-rank/checks/DKSW/NormDescent"
ND="$ROOT/.scratch/dk-sw-smx6716l4-m2-review/m2"
DEPS="$ROOT/.scratch/dk-sw-smx5td7ba-m2-review/replay-build"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT="$HERE/build"
LOGS="$HERE/logs"
mkdir -p "$OUT" "$LOGS"
rm -f "$OUT/CyclotomicNormCongruence.olean" "$OUT/Inspect.olean" \
  "$LOGS/CyclotomicNormCongruence.log" "$LOGS/Inspect.log" "$HERE/Replay.log"
START="$(date +%s%3N)"

# Accepted dependencies: check their own receipts, source manifests and objects.
(cd "$M6" && sha256sum -c NewResults.sha256) > "$LOGS/M6SourceCheck.log"
(cd "$M6" && sha256sum -c DependencyObjects.sha256) > "$LOGS/M6ObjectCheck.log"
(cd "$ROOT" && sha256sum -c "$M6/DependencySources.sha256") > "$LOGS/M6DependencySourceCheck.log"
rg -q 'M6_REPLAY_OK: 7 implementations \+ inspector rebuilt; 23 standard-only axiom reports; 23 expanded signatures.' \
  "$M6/Replay.log"
test -s "$M6/build/ClassicalCyclotomicEndpoint.olean"
(cd "$NDSRC" && sha256sum -c NewResults.sha256) > "$LOGS/NormDescentCanonicalSourceCheck.log"
(cd "$ND" && sha256sum -c NewResults.sha256) > "$LOGS/NormDescentFrozenSourceCheck.log"
(cd "$ROOT" && sha256sum -c "$NDSRC/DependencyObjects.sha256") > "$LOGS/NormDescentObjectCheck.log"
rg -q 'M2_NORM_REPLAY_OK: implementation \+ inspector rebuilt; 11 standard-only axiom reports; 11 expanded signatures.' \
  "$ND/Replay.log"
test -s "$ND/build/CyclotomicNormDescent.olean"
# The canonical adoption differs from the frozen review only by trailing whitespace.
diff -Z -q "$ND/CyclotomicNormDescent.lean" "$NDSRC/CyclotomicNormDescent.lean" \
  > "$LOGS/NormDescentWhitespaceOnly.diff"
sha256sum -c "$CS/ReplaySources.sha256" > "$LOGS/ClassicalSmoothingSourceCheck.log"
rg -q 'M2_REPLAY_OK: 14 modules; 61 standard-only axiom reports' \
  "$ROOT/.scratch/dk-sw-smx5td7ba-m2-review/Replay.log"

cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *':/opt/mathlib/'*|*':/opt/lean/'*)
    echo 'REFUSED inherited non-pinned Lean library path' >&2; exit 1;;
esac
"$ELAN" run "$TC" lean --version > "$HERE/Toolchain.log"
{
  echo "source_tree=$TREE"
  git -C "$TREE" rev-parse HEAD
  python3 - "$TREE/lake-manifest.json" <<'PY'
import json,sys
for p in json.load(open(sys.argv[1]))['packages']:
    if p.get('name') in {'mathlib','dedekind_zeta'}:
        print(p['name'],p['rev'])
PY
  echo "endpoint=$M6/build/ClassicalCyclotomicEndpoint.olean"
  echo "norm_descent=$ND/build/CyclotomicNormDescent.olean"
  echo 'norm_descent_source_comparison=diff -Z -q (trailing whitespace only)'
  echo 'incremental_only=true (accepted dependency objects reused after receipt/hash checks)'
} > "$HERE/SourceRevisions.log"
cd "$HERE"

build_one () {
  local name="$1" t0 t1 status
  echo "REBUILD $name" | tee -a "$HERE/Replay.log"
  t0="$(date +%s%3N)"
  if (flock 9; env -u LEAN_PATH LEAN_PATH="$OUT:$ND/build:$M6/build:$DEPS:$LP" \
      "$ELAN" run "$TC" lean \
      -j 1 --tstack=400000 -R "$HERE" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
      -o "$OUT/$name.olean" "$HERE/$name.lean") \
      9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$LOGS/$name.log" 2>&1; then
    status=0
  else
    status=$?
    cat "$LOGS/$name.log" | tee -a "$HERE/Replay.log"
    return "$status"
  fi
  test -s "$OUT/$name.olean"
  cat "$LOGS/$name.log" | tee -a "$HERE/Replay.log"
  t1="$(date +%s%3N)"
  echo "REBUILT $name elapsed_ms=$((t1-t0))" | tee -a "$HERE/Replay.log"
}

build_one CyclotomicNormCongruence
build_one Inspect

python3 - "$LOGS" "$HERE" "$START" <<'PY' | tee -a "$HERE/Replay.log"
from pathlib import Path
import re,sys,hashlib,time
logs,here=map(Path,sys.argv[1:3])
start=int(sys.argv[3])
allowed={'propext','Classical.choice','Quot.sound'}
expected={
 'New.OddPart.NormDescent.valuation_prod_sub_one_lt_one',
 'New.OddPart.NormDescent.valuation_algebraMap_norm_sub_one_lt_one',
 'New.OddPart.NormDescent.nonempty_placesOver',
 'New.OddPart.NormDescent.valuation_norm_sub_one_lt_one',
 'New.OddPart.exists_cyclotomic_smoothed_unit_norm_descent_with_congruence',
}
text=(logs/'CyclotomicNormCongruence.log').read_text()
rows=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",text,re.S)
names={n for n,_ in rows}
assert names==expected,(names^expected)
assert len(rows)==len(expected),(len(rows),len(expected))
for name,row in rows:
    assert {x.strip() for x in row.split(',')} <= allowed,(name,row)
assert not re.search(r'sorryAx|\berror(?:\(|:)',text,re.I),'implementation log'
inspect=(logs/'Inspect.log').read_text()
assert not re.search(r'sorryAx|\berror(?:\(|:)',inspect,re.I),'Inspect log'
for name in expected:
    assert name in inspect,f'missing expanded signature: {name}'
for srcname in ['CyclotomicNormCongruence.lean','Inspect.lean']:
    src=(here/srcname).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',src,re.M),srcname
elapsed=int(time.time_ns()//1_000_000)-start
print(f'M6_CONGRUENCE_REPLAY_OK: implementation + inspector rebuilt; 5 standard-only axiom reports; 5 expanded signatures; elapsed_ms={elapsed}')
files=[here/'CyclotomicNormCongruence.lean',here/'Inspect.lean',here/'replay.sh',
       logs/'CyclotomicNormCongruence.log',logs/'Inspect.log']
lines=[]
for p in files:
    h=hashlib.sha256(p.read_bytes()).hexdigest()
    lines.append(f'{h}  {p.relative_to(here)}')
(here/'NewResults.sha256').write_text('\n'.join(lines)+'\n')
PY

sha256sum "$ND/build/CyclotomicNormDescent.olean" \
  "$M6/build/ClassicalCyclotomicEndpoint.olean" \
  "$TREE/.lake/build/lib/lean/Lib/Tate/SemilocalAlgebras/Galois.olean" \
  "$TREE/.lake/build/lib/lean/Lib/Tate/SemilocalAlgebras/NormTrace.olean" \
  "$TREE/.lake/build/lib/lean/Lib/ClassField/Local/ArtinMap.olean" \
  > "$HERE/DependencyObjects.sha256"
sha256sum "$NDSRC/CyclotomicNormDescent.lean" \
  "$ND/CyclotomicNormDescent.lean" "$ND/Replay.log" \
  "$M6/ClassicalCyclotomicEndpoint.lean" "$M6/Replay.log" \
  "$CS/ReplaySources.sha256" \
  > "$HERE/DependencySources.sha256"
