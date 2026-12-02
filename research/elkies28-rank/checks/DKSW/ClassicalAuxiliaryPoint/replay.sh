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
rm -f build/ClassicalAuxiliaryPoint.olean build/ClassicalAuxiliaryInput.olean \
  build/Signature.olean build/replay.log build/signature.log
(
  flock 9
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$TREE/lean" -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/ClassicalAuxiliaryPoint.olean" "$HERE/ClassicalAuxiliaryPoint.lean"
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$TREE/lean" -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/ClassicalAuxiliaryInput.olean" "$HERE/ClassicalAuxiliaryInput.lean"
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$HERE/build/replay.log" 2>&1 || {
  status=$?
  cat "$HERE/build/replay.log"
  exit "$status"
}
(
  flock 9
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$TREE/lean" -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/Signature.olean" "$HERE/Signature.lean"
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$HERE/build/signature.log" 2>&1 || {
  status=$?
  cat "$HERE/build/signature.log"
  exit "$status"
}
test -s build/ClassicalAuxiliaryPoint.olean
test -s build/ClassicalAuxiliaryInput.olean
test -s build/Signature.olean
cat build/replay.log
python3 - "$HERE" <<'PY'
from pathlib import Path
import re,sys
D=Path(sys.argv[1])
text=(D/'build/replay.log').read_text()
signature=(D/'build/signature.log').read_text()
expected=[
 'ERH.DKRibet.charpoly_at_frobenius_of_classical',
 'ERH.DKRibet.auxiliaryHilbertPoint_of_classical',
 'ERH.DKRibet.ClassicalAuxiliaryPoint.toAuxiliary',
 'ERH.DKRibet.StabilizedClassicalInput.auxiliary',
 'ERH.DKRibet.LocalizedAttachmentInput.of_classical',
 'New.OddPart.SelmerLayer.LayerRibetDatum.ideal_eq_of_cone_cusps_classical',
 'New.OddPart.SelmerLayer.LayerRibetDatum.polynomial_mem_fitt_of_classical']
for name in expected:
 assert name in text, name
rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
assert len(rows)==7, len(rows)
allowed={'propext','Classical.choice','Quot.sound'}
assert all({x.strip() for x in row.split(',')} <= allowed for row in rows), rows
assert 'sorryAx' not in text+signature
assert 'declaration uses `sorry`' not in text+signature
assert not re.search(r'\berror(?:\(|:)',text+signature,re.I)
for path in [D/'ClassicalAuxiliaryPoint.lean',D/'ClassicalAuxiliaryInput.lean',D/'Signature.lean']:
 source=path.read_text()
 assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',source,re.M),path
for name in ['ERH.DKRibet.ClassicalAuxiliaryPoint','ERH.DKRibet.StabilizedClassicalInput']:
 assert name in signature,name
print('M7_CLASSICAL_AUXILIARY_REPLAY_OK: two modules, expanded signatures, seven standard-axiom reports.')
PY
sha256sum ClassicalAuxiliaryPoint.lean ClassicalAuxiliaryInput.lean Signature.lean replay.sh RESULT.md \
  > sources.sha256
printf 'Signature log: %s lines\n' "$(wc -l < build/signature.log)"
cat sources.sha256
