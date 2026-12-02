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
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED old Lean path' >&2; exit 2;;
esac
printf '%s\n' "$LP" > "$HERE/build/lean-path.txt"
printf 'source %s\n' "$(git -C "$TREE" rev-parse HEAD)" > "$HERE/build/source-revision.txt"
cd "$HERE"
rm -f build/SelmerOrbitDeletion.olean build/SelmerOrbitDeletion.log
printf 'queued %s\n' "$(date -u +%FT%TZ)" > build/compile-times.log
set +e
(flock 9
  printf 'started %s\n' "$(date -u +%FT%TZ)" >> build/compile-times.log
  env -u LEAN_PATH LEAN_PATH="$LP" "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
    -R "$HERE" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/SelmerOrbitDeletion.olean" "$HERE/SelmerOrbitDeletion.lean"
  status=$?
  printf 'finished %s status=%s\n' "$(date -u +%FT%TZ)" "$status" >> build/compile-times.log
  exit "$status"
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > build/SelmerOrbitDeletion.log 2>&1
status=$?
set -e
cat build/compile-times.log >> build/SelmerOrbitDeletion.log
cat build/SelmerOrbitDeletion.log
if [ "$status" -ne 0 ]; then exit "$status"; fi
test -s build/SelmerOrbitDeletion.olean
python3 - <<'PY' > build/axiom-audit.log
from pathlib import Path
import re
D = Path('.')
text = (D/'build/SelmerOrbitDeletion.log').read_text()
rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
assert len(rows) == 8, len(rows)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for row in rows:
    got = {a.strip() for a in row.split(',')}
    assert got <= allowed, got
assert not re.search(r'sorryAx|declaration uses sorry|\berror(?:\(|:)', text, re.I)
source = (D/'SelmerOrbitDeletion.lean').read_text()
assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b', source, re.M)
required = [
 'fitt_permutationModule_eq_span_sub_one',
 'exists_mem_fitt_quotient_of_mem_fitt_of_exact',
 'fitt_quotient_eq_mul_sub_one_of_exact',
 'functionRep_single',
 'cosetFunctionRepEquiv',
 'cosetFunctionLinearEquiv',
 'fitt_largeSel_eq_smallSel_mul_sub_one',
 'exists_mem_fitt_smallSel_of_mem_fitt_largeSel',
]
for name in required:
    assert f'axioms DKSW.SelmerDeletion.{name}' in source or \
      f'axioms New.OddPart.RitterWeiss.Tate.{name}' in source, name
print('M5_SELMER_ORBIT_REPLAY_OK: 8 standard-axiom reports; Lean 4.36 clean rebuild.')
PY
cat build/axiom-audit.log
sha256sum SelmerOrbitDeletion.lean RESULT.md replay.sh \
  "$TREE/lean/New/Congruences/BrumerStark/SelmerRemovedPlaces.lean" \
  "$TREE/lean/New/Congruences/FirstOrder/RitterWeissMovePlaceEquality.lean" \
  > ReplaySources.sha256
printf 'TREE_revision %s\n' "$(git -C "$TREE" rev-parse HEAD)" >> ReplaySources.sha256
cat ReplaySources.sha256
