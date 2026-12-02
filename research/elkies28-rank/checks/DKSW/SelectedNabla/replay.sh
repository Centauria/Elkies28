#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="${ELAN:-$HOME/.elan/bin/elan}"
TC=leanprover/lean4:v4.36.0
EXPECTED_LEAN=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
EXPECTED_MATHLIB=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
EXPECTED_DEDEKIND=15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4

"$ELAN" run "$TC" lean --version | tee "$HERE/toolchain.tmp"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
rg -q "$EXPECTED_LEAN" "$HERE/toolchain.tmp"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = "$EXPECTED_MATHLIB"
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = "$EXPECTED_DEDEKIND"
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED: inherited system Lean library path' >&2; exit 2;; esac
cd "$HERE"
rm -rf build logs
mkdir -p build logs
mv toolchain.tmp logs/toolchain.log
printf '%s\n' "$LP" > logs/lean-path.txt
{
  printf 'REPO %s\n' "$(git -C "$ROOT" rev-parse HEAD)"
  printf 'TREE %s\n' "$(git -C "$TREE" rev-parse HEAD)"
  printf 'EXPECTED_LEAN %s\n' "$EXPECTED_LEAN"
  printf 'MATHLIB %s\n' "$EXPECTED_MATHLIB"
  printf 'DEDEKIND %s\n' "$EXPECTED_DEDEKIND"
} > logs/revisions.txt
: > logs/replay.log
: > logs/compile-times.log

compile() {
  local src="$1" out="$2" name="$3"
  (flock 9
    printf 'started %s %s\n' "$(date -u +%FT%TZ)" "$name" >> logs/compile-times.log
    env -u LEAN_PATH LEAN_PATH="$HERE/build:$LP" "$ELAN" run "$TC" lean \
      -j 1 --tstack=400000 -R "$TREE/lean" -R "$HERE" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=16000000 \
      -Dpp.unicode.fun=true -o "$HERE/build/$out" "$src"
    printf 'finished %s %s\n' "$(date -u +%FT%TZ)" "$name" >> logs/compile-times.log
  ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
    > "logs/$name.log" 2>&1 || { cat "logs/$name.log"; exit 1; }
  test -s "build/$out"
  cat "logs/$name.log" >> logs/replay.log
  cat "logs/$name.log"
}

compile "$HERE/SelectedNablaPrelude.lean" SelectedNablaPrelude.olean SelectedNablaPrelude
compile "$HERE/SelectedNablaFitting.lean" SelectedNablaFitting.olean SelectedNablaFitting
compile "$HERE/SelectedNablaOrdinary.lean" SelectedNablaOrdinary.olean SelectedNablaOrdinary
compile "$HERE/InspectSelected.lean" InspectSelected.olean InspectSelected

python3 - "$HERE" <<'PY'
from pathlib import Path
import re, sys
D = Path(sys.argv[1])
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
checks = [('SelectedNablaFitting', 1), ('SelectedNablaOrdinary', 1),
          ('InspectSelected', 10)]
for name, count in checks:
    text = (D / 'logs' / f'{name}.log').read_text()
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    assert len(rows) == count, (name, len(rows), count)
    for row in rows:
        got = {x.strip() for x in row.split(',')}
        assert got <= allowed, (name, got)
    assert 'sorryAx' not in text
    assert 'declaration uses `sorry`' not in text
    assert not re.search(r'\berror(?:\(|:)', text, re.I)
for name in ['SelectedNablaPrelude.lean', 'SelectedNablaFitting.lean',
             'SelectedNablaOrdinary.lean', 'InspectSelected.lean']:
    src = (D / name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b', src, re.M), name
inspect = (D / 'logs' / 'InspectSelected.log').read_text()
for name in [
    'New.BrumerStark.dyadic_fitt_markedEmpty_eq_span_of_ribet_surjection',
    'New.BrumerStark.dyadic_fitt_markedEmpty_eq_span_of_ordinary_congruence']:
    assert name in inspect, name
print('M3_SELECTED_NABLA_REPLAY_OK: two principal theorems, expanded signatures, standard axioms only.')
PY

sha256sum SelectedNablaPrelude.lean SelectedNablaFitting.lean \
  SelectedNablaOrdinary.lean InspectSelected.lean replay.sh RESULT.md \
  "$TREE/lean/New/Congruences/BrumerStark/LayerGroupRingIndex.lean" \
  "$TREE/lean/New/Congruences/BrumerStark/RibetNablaFitting.lean" \
  "$TREE/lean/New/Congruences/BrumerStark/RibetNablaBaseChange.lean" \
  "$TREE/lean/Lib/General/Algebra/FittingIdealOfModule.lean" \
  "$TREE/lean/Lib/General/Algebra/FittingIdealInclusionEquality.lean" \
  > logs/sources.sha256
cat logs/sources.sha256
