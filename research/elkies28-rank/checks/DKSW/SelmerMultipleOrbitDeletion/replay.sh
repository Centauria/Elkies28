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
test "$(sha256sum "$HERE/SelmerOrbitDeletion.lean" | cut -d' ' -f1)" = \
  e85d344ccfe4a1fe9eec4417ef43b16a9964174a1190b385ec46756cb7d36a97
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED old Lean path' >&2; exit 2;;
esac
cd "$HERE"
printf '%s\n' "$LP" > build/lean-path.txt
printf 'source %s\n' "$(git -C "$TREE" rev-parse HEAD)" > build/source-revision.txt
printf 'coordinator %s\n' "$(git -C "$ROOT" rev-parse HEAD)" >> build/source-revision.txt
rm -f build/SelmerOrbitDeletion.olean build/SelmerMultipleOrbitDeletion.olean \
  build/Inspect.olean build/SelmerOrbitDeletion.log \
  build/SelmerMultipleOrbitDeletion.log build/Inspect.log build/axiom-audit.log
: > build/compile-times.log
set +e
(
  flock 9
  set -e
  for name in SelmerOrbitDeletion SelmerMultipleOrbitDeletion Inspect; do
    printf 'started %s %s\n' "$name" "$(date -u +%FT%TZ)" >> build/compile-times.log
    if [ "$name" = SelmerOrbitDeletion ]; then RUN_LP="$LP"; else RUN_LP="$LP:$HERE/build"; fi
    env -u LEAN_PATH LEAN_PATH="$RUN_LP" "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
      -R "$HERE" -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
      -o "$HERE/build/$name.olean" "$HERE/$name.lean" > "$HERE/build/$name.log" 2>&1
    printf 'finished %s %s status=0\n' "$name" "$(date -u +%FT%TZ)" >> build/compile-times.log
  done
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock"
status=$?
set -e
cat build/compile-times.log
cat build/SelmerMultipleOrbitDeletion.log
cat build/Inspect.log
if [ "$status" -ne 0 ]; then
  cat build/SelmerOrbitDeletion.log >&2
  printf 'replay failed with status %s\n' "$status" >&2
  exit "$status"
fi
test -s build/SelmerOrbitDeletion.olean
test -s build/SelmerMultipleOrbitDeletion.olean
test -s build/Inspect.olean
python3 - <<'PY' | tee build/axiom-audit.log
from pathlib import Path
import re
D = Path('.')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
expected = {
    'SelmerOrbitDeletion': 8,
    'SelmerMultipleOrbitDeletion': 2,
    'Inspect': 2,
}
for name, count in expected.items():
    text = (D / 'build' / f'{name}.log').read_text()
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    assert len(rows) == count, (name, len(rows), count)
    for row in rows:
        got = {a.strip() for a in row.split(',')}
        assert got <= allowed, (name, got)
    assert not re.search(r'sorryAx|declaration uses sorry|\berror(?:\(|:)', text, re.I)
for name in ('SelmerOrbitDeletion', 'SelmerMultipleOrbitDeletion', 'Inspect'):
    source = (D / f'{name}.lean').read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         source, re.M), name
inspection = (D / 'build' / 'Inspect.log').read_text()
for theorem in ('fitt_initialSel_eq_terminalSel_mul_span_prod',
                'exists_mem_fitt_terminalSel_of_mem_fitt_initialSel'):
    assert f'theorem DKSW.SelmerDeletion.{theorem}' in inspection, theorem
    assert 'Fin n' in inspection
print('M6_SELMER_MULTIPLE_ORBIT_REPLAY_OK: R39 plus two finite-chain theorems;')
print('12 standard-only axiom reports and both expanded signatures verified.')
PY
sha256sum SelmerOrbitDeletion.lean SelmerMultipleOrbitDeletion.lean Inspect.lean \
  RESULT.md replay.sh \
  "$TREE/lean/New/Congruences/BrumerStark/SelmerRemovedPlaces.lean" \
  "$TREE/lean/New/Congruences/FirstOrder/RitterWeissMovePlaceEquality.lean" \
  > Sources.sha256
printf 'TREE_revision %s\n' "$(git -C "$TREE" rev-parse HEAD)" >> Sources.sha256
printf 'COORDINATOR_revision %s\n' "$(git -C "$ROOT" rev-parse HEAD)" >> Sources.sha256
cat Sources.sha256
