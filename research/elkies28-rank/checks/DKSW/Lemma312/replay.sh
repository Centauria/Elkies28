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
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in
  *":/opt/mathlib/"*|*":/opt/lean/"*)
    printf 'REFUSED: inherited system Lean library path\n' >&2
    exit 1 ;;
esac
printf '%s' "$LP" > "$HERE/build/lean-path.txt"
cd "$HERE"
rm -f build/replay.olean build/replay.log
(flock 9; env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
  -j 1 --tstack=400000 -R "$HERE" \
  -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
  -o "$HERE/build/replay.olean" "$HERE/DKSWLemma312.lean") \
  9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$HERE/build/replay.log" 2>&1 || {
    status=$?
    cat "$HERE/build/replay.log"
    exit "$status"
  }
test -s build/replay.olean
cat build/replay.log
python3 - "$HERE" <<'PY'
from pathlib import Path
import re,sys
D=Path(sys.argv[1])
text=(D/'build/replay.log').read_text()
rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
assert len(rows)==1, len(rows)
allowed={'propext','Classical.choice','Quot.sound'}
assert {x.strip() for x in rows[0].split(',')} <= allowed, rows[0]
assert 'sorryAx' not in text
assert not re.search(r'\berror(?:\(|:)',text,re.I)
source=(D/'DKSWLemma312.lean').read_text()
assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',source,re.M)
print('DKSW_LEMMA312_REPLAY_OK: GL2 producer rebuilt; one standard-axiom report.')
PY
sha256sum DKSWLemma312.lean replay.sh RESULT.md > sources.sha256
cat sources.sha256
