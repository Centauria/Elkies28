#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
M6="$ROOT/.ultramath/smx62h1pg/m6"
DEPS="$ROOT/.scratch/dk-sw-smx5td7ba-m2-review/replay-build"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT="$HERE/build"
LOGS="$HERE/logs"
mkdir -p "$OUT" "$LOGS"
rm -f "$OUT/CyclotomicNormDescent.olean" "$OUT/Inspect.olean" \
  "$LOGS/CyclotomicNormDescent.log" "$LOGS/Inspect.log" "$HERE/Replay.log"

# Check the exact old endpoint sources, objects and prior replay receipt.
(cd "$M6" && sha256sum -c NewResults.sha256) > "$LOGS/M6SourceCheck.log"
(cd "$M6" && sha256sum -c DependencyObjects.sha256) > "$LOGS/M6ObjectCheck.log"
(cd "$ROOT" && sha256sum -c "$M6/DependencySources.sha256") > "$LOGS/M6DependencySourceCheck.log"
rg -q 'M6_REPLAY_OK: 7 implementations \+ inspector rebuilt; 23 standard-only axiom reports; 23 expanded signatures.' \
  "$M6/Replay.log"
test -s "$M6/build/ClassicalCyclotomicEndpoint.olean"

cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *':/opt/mathlib/'*|*':/opt/lean/'*)
    echo 'REFUSED inherited Lean 4.33 library path' >&2; exit 1;;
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
  echo "m6_endpoint=$M6"
  echo "m6_replay=$M6/Replay.log"
  echo "incremental_only=true (old endpoint and pinned library objects reused after hash/receipt checks)"
} > "$HERE/SourceRevisions.log"
cd "$HERE"

build_one () {
  local name="$1"
  echo "REBUILD $name" | tee -a "$HERE/Replay.log"
  (flock 9; env -u LEAN_PATH LEAN_PATH="$OUT:$M6/build:$DEPS:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$OUT/$name.olean" "$HERE/$name.lean") \
    9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$LOGS/$name.log" 2>&1 || {
      status=$?; cat "$LOGS/$name.log" | tee -a "$HERE/Replay.log"; exit "$status"; }
  test -s "$OUT/$name.olean"
  cat "$LOGS/$name.log" | tee -a "$HERE/Replay.log"
}

build_one CyclotomicNormDescent
build_one Inspect

python3 - "$LOGS" "$HERE" <<'PY' | tee -a "$HERE/Replay.log"
from pathlib import Path
import re,sys,hashlib
logs,here=map(Path,sys.argv[1:])
allowed={'propext','Classical.choice','Quot.sound'}
expected={
 'New.OddPart.NormDescent.locMap_eq_completionMap',
 'New.OddPart.NormDescent.algebra_locMap_eq_completionMap',
 'New.OddPart.NormDescent.valuation_algebraNorm_completionMap',
 'New.OddPart.NormDescent.valuation_norm_eq_prod_pow_inertiaDeg',
 'New.OddPart.NormDescent.below_below_of_tower',
 'New.OddPart.NormDescent.complexNorm_algebraNorm_eq_one',
 'New.OddPart.NormDescent.neg_log_valuation_norm_eq_sum_inertiaDeg',
 'New.OddPart.exists_cyclotomic_smoothed_unit_norm_descent',
 'New.OddPart.cyclotomicDirichletCharacter_natCast_ne_zero',
 'New.OddPart.cyclotomic_smoothing_sub_ne_zero_iff',
 'New.OddPart.cyclotomic_smoothing_prefix_ne_zero_iff',
}
text=(logs/'CyclotomicNormDescent.log').read_text()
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
for srcname in ['CyclotomicNormDescent.lean','Inspect.lean']:
    src=(here/srcname).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',src,re.M),srcname
print('M2_NORM_REPLAY_OK: implementation + inspector rebuilt; 11 standard-only axiom reports; 11 expanded signatures.')
files=[here/'CyclotomicNormDescent.lean',here/'Inspect.lean',here/'replay.sh',
       logs/'CyclotomicNormDescent.log',logs/'Inspect.log']
lines=[]
for p in files:
    h=hashlib.sha256(p.read_bytes()).hexdigest()
    lines.append(f'{h}  {p.relative_to(here)}')
(here/'NewResults.sha256').write_text('\n'.join(lines)+'\n')
PY

sha256sum "$M6/build/ClassicalCyclotomicEndpoint.olean" \
  "$TREE/.lake/build/lib/lean/Lib/ClassField/Local/ArtinMap.olean" \
  "$TREE/.lake/build/lib/lean/Lib/Tate/SemilocalAlgebras/NormTrace.olean" \
  > "$HERE/DependencyObjects.sha256"
