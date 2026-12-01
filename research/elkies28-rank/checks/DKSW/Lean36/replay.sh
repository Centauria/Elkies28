#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# Lean36 -> DKSW -> checks -> elkies28-rank -> research -> repository root.
ROOT="$(cd "$HERE/../../../../.." && pwd)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="${ELAN:-$HOME/.elan/bin/elan}"
TOOLCHAIN=leanprover/lean4:v4.36.0
"$ELAN" run "$TOOLCHAIN" lean --version | tee "$HERE/toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TOOLCHAIN"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TOOLCHAIN" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *":/opt/mathlib/"*|*":/opt/lean/"*)
    printf 'REFUSED: inherited 4.33 library path\n' >&2
    exit 1 ;;
esac
printf '%s\n' "$LP" > "$HERE/lean-path.txt"
# Verify the compiler that lake actually executes, not just the outer elan proxy.
env -u LEAN_PATH "$ELAN" run "$TOOLCHAIN" lake env env LEAN_PATH="$HERE:$LP" \
  bash -c 'command -v lean; lean --version' | tee "$HERE/actual-lean-env.log"
rg -q 'version 4.36.0.*611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' \
  "$HERE/actual-lean-env.log"
export LEAN_PATH="$HERE:$LP"
for module in New/Congruences/FirstOrder/RibetLayerMinus \
                New/Congruences/FirstOrder/RitterWeissLayer; do
  if [[ ! -s "$TREE/.lake/build/lib/lean/$module.olean" ]]; then
    printf 'MISSING required real 4.36 layer artifact: %s\n' "$module" >&2
    exit 2
  fi
done
: > "$HERE/replay.log"
for name in SmoothUnitQuotient ActionIdentity DyadicLayerInstantiation; do
  printf '\nREBUILD %s\n' "$name" | tee -a "$HERE/replay.log"
  rm -f "$HERE/$name.olean"
  /usr/bin/time -v lean -j 1 --tstack=400000 -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
    -Dpp.unicode.fun=true \
    -o "$HERE/$name.olean" "$HERE/$name.lean" \
    > "$HERE/$name.replay.log" 2>&1 || {
      status=$?
      cat "$HERE/$name.replay.log" >> "$HERE/replay.log"
      cat "$HERE/$name.replay.log"
      exit "$status"
    }
  test -s "$HERE/$name.olean"
  cat "$HERE/$name.replay.log" | tee -a "$HERE/replay.log"
done
python3 - "$HERE" > "$HERE/axiom-audit.log" 2>&1 <<'AXIOM_AUDIT'
from pathlib import Path
import re, sys
D=Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
for name,count in [('SmoothUnitQuotient',3),('ActionIdentity',4),('DyadicLayerInstantiation',5)]:
    text=(D/f'{name}.replay.log').read_text()
    rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
    assert len(rows)==count,(name,len(rows),count)
    for row in rows:
        got={a.strip() for a in row.split(',')}
        assert got <= allowed,(name,got)
    assert not re.search(r'sorryAx|\berror(?:\(|:)',text,re.I),name
for path in D.glob('*.lean'):
    text=path.read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',text,re.M),path
print('LEAN36_ADAPTER_OK: 12 declarations; standard axioms; clean source-root rebuild.')
AXIOM_AUDIT
cat "$HERE/axiom-audit.log" | tee -a "$HERE/replay.log"
sha256sum "$HERE/SmoothUnitQuotient.lean" "$HERE/ActionIdentity.lean" \
  "$HERE/DyadicLayerInstantiation.lean" > "$HERE/replayed-sources.sha256"
