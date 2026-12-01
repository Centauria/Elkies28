#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
CHECKS="$ROOT/research/elkies28-rank/checks/DKSW"
ELAN="${ELAN:-$HOME/.elan/bin/elan}"
TC=leanprover/lean4:v4.36.0
"$ELAN" run "$TC" lean --version | tee "$HERE/toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *":/opt/mathlib/"*|*":/opt/lean/"*)
    printf 'REFUSED: inherited 4.33 library path\n' >&2
    exit 1 ;;
esac
printf '%s\n' "$LP" > "$HERE/lean-path.txt"
for module in New/Congruences/FirstOrder/RibetLayerMinus \
                New/Congruences/FirstOrder/RitterWeissLayer \
                New/Congruences/FirstOrder/RitterWeissLayerGroup \
                New/Congruences/FirstOrder/RitterWeissRealPlace; do
  test -s "$TREE/.lake/build/lib/lean/$module.olean" || {
    printf 'MISSING required real 4.36 layer artifact: %s\n' "$module" >&2
    exit 2
  }
done
cd "$HERE"
export LEAN_PATH="$HERE:$LP"
: > "$HERE/replay.log"
compile_external() {
  local name="$1"
  printf '\nREBUILD external %s\n' "$name" | tee -a "$HERE/replay.log"
  (flock 9; env -u LEAN_PATH LEAN_PATH="$HERE:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$CHECKS" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
    -Dpp.unicode.fun=true -o "$HERE/$name.replay.olean" \
    "$CHECKS/$name.lean") 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    > "$HERE/$name.replay.log" 2>&1 || {
      status=$?
      cat "$HERE/$name.replay.log" | tee -a "$HERE/replay.log"
      exit "$status"
    }
  test -s "$HERE/$name.replay.olean"
  mv "$HERE/$name.replay.olean" "$HERE/$name.olean"
  cat "$HERE/$name.replay.log" | tee -a "$HERE/replay.log"
}
compile_own() {
  local name="$1"
  printf '\nREBUILD %s\n' "$name" | tee -a "$HERE/replay.log"
  (flock 9; env -u LEAN_PATH LEAN_PATH="$HERE:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
    -Dpp.unicode.fun=true -o "$HERE/$name.replay.olean" \
    "$HERE/$name.lean") 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    > "$HERE/$name.replay.log" 2>&1 || {
      status=$?
      cat "$HERE/$name.replay.log" | tee -a "$HERE/replay.log"
      exit "$status"
    }
  test -s "$HERE/$name.replay.olean"
  mv "$HERE/$name.replay.olean" "$HERE/$name.olean"
  cat "$HERE/$name.replay.log" | tee -a "$HERE/replay.log"
}
compile_external DyadicIntegralKernel
compile_external AwayTwoIntegralKernel
compile_own IdeleIdealTransport
compile_own LocalizedRayCorrection
compile_own FullRayPrincipalCorrection
compile_own FullRayGroupRingTransport
compile_own FullRayGroupRingPrincipal
compile_own RealPlaceFullRayTransport
python3 - "$HERE" > "$HERE/axiom-audit.log" 2>&1 <<'AUDIT'
from pathlib import Path
import re, sys
D=Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
expected={
 'DyadicIntegralKernel':4,
 'AwayTwoIntegralKernel':2,
 'IdeleIdealTransport':6,
 'LocalizedRayCorrection':3,
 'FullRayPrincipalCorrection':6,
 'FullRayGroupRingTransport':5,
 'FullRayGroupRingPrincipal':1,
 'RealPlaceFullRayTransport':2,
}
for name,count in expected.items():
    text=(D/f'{name}.replay.log').read_text()
    rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
    assert len(rows)==count,(name,len(rows),count)
    for row in rows:
        got={a.strip() for a in row.split(',')}
        assert got <= allowed,(name,got)
    assert not re.search(r'sorryAx|\berror(?:\(|:)',text,re.I),name
for name in list(expected)[2:]:
    text=(D/f'{name}.lean').read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',text,re.M),name
print('M5_FULL_RAY_TRANSPORT_OK: 29 standard-axiom declaration reports; eight clean rebuilds.')
AUDIT
cat "$HERE/axiom-audit.log" | tee -a "$HERE/replay.log"
sha256sum "$HERE/IdeleIdealTransport.lean" "$HERE/LocalizedRayCorrection.lean" \
  "$HERE/FullRayPrincipalCorrection.lean" "$HERE/FullRayGroupRingTransport.lean" \
  "$HERE/FullRayGroupRingPrincipal.lean" "$HERE/RealPlaceFullRayTransport.lean" \
  "$CHECKS/DyadicIntegralKernel.lean" "$CHECKS/AwayTwoIntegralKernel.lean" \
  > "$HERE/replayed-sources.sha256"
