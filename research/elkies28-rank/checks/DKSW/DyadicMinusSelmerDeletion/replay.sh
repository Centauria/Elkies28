#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
R39="$ROOT/research/elkies28-rank/checks/DKSW/SelmerOrbitDeletion"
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
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED old Lean path' >&2; exit 2;;
esac
printf '%s\n' "$LP" > "$HERE/build/lean-path.txt"
printf 'coordinator %s\n' "$(git -C "$ROOT" rev-parse HEAD)" > "$HERE/build/source-revision.txt"
printf 'source %s\n' "$(git -C "$TREE" rev-parse HEAD)" >> "$HERE/build/source-revision.txt"
cd "$HERE"
rm -f build/SelmerOrbitDeletion.olean build/SelmerOrbitDeletion.log \
  build/DyadicMinusSelmerDeletion.olean build/DyadicMinusSelmerDeletion.log \
  build/Inspect.olean build/Inspect.log
printf 'queued %s\n' "$(date -u +%FT%TZ)" > build/compile-times.log
status=0
(flock 9
  printf 'R39 started %s\n' "$(date -u +%FT%TZ)" >> build/compile-times.log
  env -u LEAN_PATH LEAN_PATH="$LP" "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
    -R "$R39" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/SelmerOrbitDeletion.olean" "$R39/SelmerOrbitDeletion.lean"
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > build/SelmerOrbitDeletion.log 2>&1 || status=$?
printf 'R39 finished status=%s\n' "$status" >> build/compile-times.log
if [ "$status" -ne 0 ]; then cat build/SelmerOrbitDeletion.log; exit "$status"; fi
(flock 9
  printf 'main started %s\n' "$(date -u +%FT%TZ)" >> build/compile-times.log
  env -u LEAN_PATH LEAN_PATH="$LP:$HERE/build" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
    -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/DyadicMinusSelmerDeletion.olean" \
    "$HERE/DyadicMinusSelmerDeletion.lean"
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > build/DyadicMinusSelmerDeletion.log 2>&1 || status=$?
printf 'main finished status=%s\n' "$status" >> build/compile-times.log
if [ "$status" -ne 0 ]; then cat build/DyadicMinusSelmerDeletion.log; exit "$status"; fi
(flock 9
  printf 'inspect started %s\n' "$(date -u +%FT%TZ)" >> build/compile-times.log
  env -u LEAN_PATH LEAN_PATH="$LP:$HERE/build" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
    -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/Inspect.olean" "$HERE/Inspect.lean"
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > build/Inspect.log 2>&1 || status=$?
printf 'inspect finished status=%s\n' "$status" >> build/compile-times.log
if [ "$status" -ne 0 ]; then cat build/Inspect.log; exit "$status"; fi
test -s build/SelmerOrbitDeletion.olean
test -s build/DyadicMinusSelmerDeletion.olean
test -s build/Inspect.olean
python3 - <<'PY' > build/axiom-audit.log
from pathlib import Path
import re
D = Path('.')
expected = {
    'SelmerOrbitDeletion': 8,
    'DyadicMinusSelmerDeletion': 5,
    'Inspect': 5,
}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, count in expected.items():
    text = (D/'build'/f'{name}.log').read_text()
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    assert len(rows) == count, (name, len(rows), count)
    for row in rows:
        got = {a.strip() for a in row.split(',')}
        assert got <= allowed, (name, got)
    assert not re.search(r'sorryAx|declaration uses sorry|\berror(?:\(|:)', text, re.I), name
for name in ['DyadicMinusSelmerDeletion.lean', 'Inspect.lean']:
    source = (D/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         source, re.M), name
print('M3_DYADIC_MINUS_SELMER_REPLAY_OK: 18 standard-axiom reports; clean Lean 4.36 rebuild.')
PY
cat build/axiom-audit.log
sha256sum DyadicMinusSelmerDeletion.lean Inspect.lean RESULT.md replay.sh \
  "$R39/SelmerOrbitDeletion.lean" \
  "$TREE/lean/New/Congruences/FirstOrder/RitterWeissMinusCoefficients.lean" \
  "$TREE/lean/Lib/General/Algebra/FittingIdealTensor.lean" > ReplaySources.sha256
printf 'TREE_revision %s\n' "$(git -C "$TREE" rev-parse HEAD)" >> ReplaySources.sha256
cat ReplaySources.sha256
