#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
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
    printf 'REFUSED: inherited Lean 4.33 library path\n' >&2
    exit 2 ;;
esac
printf '%s\n' "$LP" > "$HERE/lean-path.txt"
env -u LEAN_PATH "$ELAN" run "$TC" lake env env LEAN_PATH="$HERE/.build:$LP" \
  bash -c 'command -v lean; lean --version' | tee "$HERE/actual-lean-env.log"
rg -q 'version 4.36.0.*611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' \
  "$HERE/actual-lean-env.log"
for module in New/Congruences/FirstOrder/RibetLayerMinus \
              New/Congruences/FirstOrder/RitterWeissLayer \
              New/Congruences/FirstOrder/RitterWeissMinusCoefficients \
              New/Congruences/BrumerStark/CharacterGroupRing; do
  if [[ ! -s "$TREE/.lake/build/lib/lean/$module.olean" ]]; then
    printf 'MISSING required genuine cached module: %s\n' "$module" >&2
    exit 2
  fi
done
cmp "$HERE/DyadicIntegralKernel.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/DyadicIntegralKernel.lean"
cmp "$HERE/AwayTwoIntegralKernel.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/AwayTwoIntegralKernel.lean"
export LEAN_PATH="$HERE/.build:$LP"
: > "$HERE/replay.log"
for name in DyadicIntegralKernel AwayTwoIntegralKernel AwayTwoDuality \
            AwayTwoGroupRing AwayTwoFitting LayerAwayTwo; do
  printf '\nREBUILD %s\n' "$name" | tee -a "$HERE/replay.log"
  rm -f "$HERE/.build/$name.olean"
  (flock 9; /usr/bin/time -v "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
    -R "$HERE" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/.build/$name.olean" "$HERE/$name.lean" \
    > "$HERE/$name.log" 2>&1) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" || {
      status=$?
      cat "$HERE/$name.log" | tee -a "$HERE/replay.log"
      exit "$status"
    }
  test -s "$HERE/.build/$name.olean"
  cat "$HERE/$name.log" | tee -a "$HERE/replay.log"
done
python3 - "$HERE" > "$HERE/axiom-audit.log" 2>&1 <<'AUDIT'
from pathlib import Path
import re, sys
D=Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
counts={'DyadicIntegralKernel':4,'AwayTwoIntegralKernel':2,'AwayTwoDuality':5,
        'AwayTwoGroupRing':6,'AwayTwoFitting':3,'LayerAwayTwo':6}
for name,count in counts.items():
    text=(D/f'{name}.log').read_text()
    rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
    assert len(rows)==count,(name,len(rows),count)
    for row in rows:
        got={a.strip() for a in row.split(',')}
        assert got <= allowed,(name,got)
    assert not re.search(r'sorryAx|declaration uses sorry|\berror(?:\(|:)',text,re.I),name
for name in [*counts]:
    text=(D/f'{name}.lean').read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',text,re.M),name
print('M3_AWAY_TWO_OK: 26 standard-axiom declaration reports; six clean rebuilds.')
AUDIT
cat "$HERE/axiom-audit.log" | tee -a "$HERE/replay.log"
sha256sum "$HERE/DyadicIntegralKernel.lean" "$HERE/AwayTwoIntegralKernel.lean" \
  "$HERE/AwayTwoDuality.lean" "$HERE/AwayTwoGroupRing.lean" \
  "$HERE/AwayTwoFitting.lean" "$HERE/LayerAwayTwo.lean" \
  > "$HERE/replayed-sources.sha256"
