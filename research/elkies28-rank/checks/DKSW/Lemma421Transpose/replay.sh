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
rm -f "$HERE/build/Lemma421Transpose.olean" \
  "$HERE/build/InspectLemma421.olean" "$HERE/build/replay.log"
(
  flock 9
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE/work" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/Lemma421Transpose.olean" \
    "$HERE/work/Lemma421Transpose.lean"
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE/work" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/InspectLemma421.olean" \
    "$HERE/work/InspectLemma421.lean"
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
  > "$HERE/build/replay.log" 2>&1 || {
  status=$?
  cat "$HERE/build/replay.log"
  exit "$status"
}
test -s "$HERE/build/Lemma421Transpose.olean"
test -s "$HERE/build/InspectLemma421.olean"
cat "$HERE/build/replay.log"
python3 - "$HERE" <<'PY'
from pathlib import Path
import re
import sys
D = Path(sys.argv[1])
text = (D / 'build/replay.log').read_text()
expected = [
 'DKSW.Lemma421.transposeCoker',
 'DKSW.Lemma421.localCokernelMap',
 'DKSW.Lemma421.transposeProjection',
 'DKSW.Lemma421.transposeProjection_surjective',
 'DKSW.Lemma421.localCokernelMap_injective',
 'DKSW.Lemma421.exact_localCokernelMap_transposeProjection',
 'DKSW.Lemma421.exists_leftSplit_of_free',
 'DKSW.Lemma421.shortExact_localCokernelMap_transposeProjection_of_free']
for name in expected:
    assert name in text, name
rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
assert len(rows) == 10, len(rows)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
assert all({x.strip() for x in row.split(',')} <= allowed for row in rows), rows
assert 'sorryAx' not in text
assert not re.search(r'\berror(?:\(|:)', text, re.I)
for rel in ['work/Lemma421Transpose.lean', 'work/InspectLemma421.lean']:
    source = (D / rel).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         source, re.M), rel
print('M1_LEMMA421_TRANSPOSE_REPLAY_OK: exact transpose-cokernel sequence; 10 standard-axiom reports.')
PY
cd "$HERE"
sha256sum work/Lemma421Transpose.lean work/InspectLemma421.lean \
  replay.sh RESULT.md > build/Sources.sha256
cat build/Sources.sha256
