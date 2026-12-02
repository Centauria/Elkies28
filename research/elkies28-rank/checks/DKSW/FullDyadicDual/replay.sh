#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
M5="$ROOT/.scratch/dk-sw-m5-independent"
R32="$ROOT/research/elkies28-rank/checks/DKSW/NormalizedDualTransport"
ELAN="${ELAN:-$HOME/.elan/bin/elan}"
TC=leanprover/lean4:v4.36.0

"$ELAN" run "$TC" lean --version
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
for module in FullRayGroupRingTransport FullRayGroupRingPrincipal DyadicIntegralKernel; do
  test -s "$M5/$module.olean"
done

cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED old Lean path' >&2; exit 2;; esac
cd "$HERE"
printf '%s\n' "$LP" > replay-lean-path.txt

WORK="$HERE/replay-build"
rm -rf "$WORK"
mkdir -p "$WORK/build" "$WORK/logs"
# Lean 4.36 treats an incomplete New directory as namespace shadowing. Mirror
# the existing cache by symlinks before adding the one missing input module.
cp -rs "$TREE/.lake/build/lib/lean/New" "$WORK/build/"

compile() {
  local root="$1" src="$2" out="$3" log="$4"
  shift 4
  mkdir -p "$(dirname "$out")"
  (flock 9
    env -u LEAN_PATH LEAN_PATH="$WORK/build:$M5:$LP" \
      "$ELAN" run "$TC" lean -j 1 --tstack=400000 -R "$root" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
      "$@" -o "$out" "$src"
  ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" >"$log" 2>&1 || {
    cat "$log"; exit 1; }
  cat "$log"
  test -s "$out"
}

compile "$HERE/src/New/LiteratureInputs" \
  "$HERE/src/New/LiteratureInputs/BrumerStarkDual.lean" \
  "$WORK/build/New/LiteratureInputs/BrumerStarkDual.olean" \
  "$WORK/logs/BrumerStarkDual.log"
compile "$R32" "$R32/RealPlaceFullRayTransport.lean" \
  "$WORK/build/RealPlaceFullRayTransport.olean" \
  "$WORK/logs/RealPlaceFullRayTransport.log"
compile "$HERE" "$HERE/PrimaryKernel.lean" "$WORK/build/PrimaryKernel.olean" \
  "$WORK/logs/PrimaryKernel.log"
compile "$HERE" "$HERE/FullDyadicDual.lean" "$WORK/build/FullDyadicDual.olean" \
  "$WORK/logs/FullDyadicDual.log"

env -u LEAN_PATH LEAN_PATH="$WORK/build:$M5:$LP" \
  "$ELAN" run "$TC" lean -R "$HERE" \
  -DautoImplicit=false -DrelaxedAutoImplicit=false "$HERE/Inspect.lean" \
  > "$WORK/logs/Inspect.log" 2>&1
cat "$WORK/logs/Inspect.log"

python3 - "$HERE" "$WORK" <<'PY'
from pathlib import Path
import re, sys
D,W=Path(sys.argv[1]),Path(sys.argv[2])
allowed={'propext','Classical.choice','Quot.sound'}
expected={'RealPlaceFullRayTransport':5,'PrimaryKernel':4,
          'FullDyadicDual':7,'Inspect':10}
for name,n in expected.items():
    text=(W/'logs'/f'{name}.log').read_text()
    rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
    assert len(rows)==n,(name,len(rows),n)
    for row in rows:
        got={x.strip() for x in row.split(',')}
        assert got <= allowed,(name,got)
    assert not re.search(r'sorryAx|declaration uses sorry|\berror(?:\(|:)',text,re.I),name
for name in ['PrimaryKernel.lean','FullDyadicDual.lean']:
    text=(D/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',text,re.M),name
print('M8_FULL_DYADIC_DUAL_REPLAY_OK: clean rebuild; 26 standard-axiom reports.')
PY

sha256sum PrimaryKernel.lean FullDyadicDual.lean Inspect.lean replay.sh \
  src/New/LiteratureInputs/BrumerStarkDual.lean \
  "$R32/RealPlaceFullRayTransport.lean" > sources.sha256
cat sources.sha256
