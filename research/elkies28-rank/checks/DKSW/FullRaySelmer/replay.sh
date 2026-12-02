#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
AWAY="$ROOT/research/elkies28-rank/checks/DKSW/AwayTwo"
DUAL="$ROOT/research/elkies28-rank/checks/DKSW/FullDualFitting"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0

"$ELAN" run "$TC" lean --version
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*)
  echo 'REFUSED: wrong inherited Lean path' >&2; exit 2;; esac
cd "$HERE"
printf '%s\n' "$LP" > replay-lean-path.txt

WORK="$HERE/replay-build"
rm -rf "$WORK"
mkdir -p "$WORK/olean" "$WORK/logs"
: > "$WORK/logs/compile-times.log"

compile() {
  local root="$1" src="$2" name="$3"
  printf 'started %s %s\n' "$(date -u +%FT%TZ)" "$name" >> "$WORK/logs/compile-times.log"
  if env -u LEAN_PATH LEAN_PATH="$WORK/olean:$LP" \
      "$ELAN" run "$TC" lean -j 1 --tstack=400000 -R "$root" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
      -o "$WORK/olean/$name.olean" "$src" \
      > "$WORK/logs/$name.log" 2>&1; then
    test -s "$WORK/olean/$name.olean"
    cat "$WORK/logs/$name.log"
    printf 'finished %s %s\n' "$(date -u +%FT%TZ)" "$name" >> "$WORK/logs/compile-times.log"
  else
    cat "$WORK/logs/$name.log"; return 1
  fi
}

(
  flock 9
  # Retained dependencies, rebuilt from source into this direction's own directory.
  for name in DyadicIntegralKernel AwayTwoIntegralKernel AwayTwoDuality \
      AwayTwoGroupRing AwayTwoFitting LayerAwayTwo; do
    compile "$AWAY" "$AWAY/$name.lean" "$name"
  done
  compile "$DUAL" "$DUAL/FullDualFitting.lean" FullDualFitting
  compile "$HERE" "$HERE/FullRaySelmer.lean" FullRaySelmer
  compile "$HERE" "$HERE/Inspect.lean" Inspect
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock"

python3 - "$HERE" "$WORK" <<'PY'
from pathlib import Path
import re, sys
D, W = Path(sys.argv[1]), Path(sys.argv[2])
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
text = (W/'logs'/'Inspect.log').read_text()
rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
assert len(rows) == 14, len(rows)
for row in rows:
    got = {a.strip() for a in row.split(',')}
    assert got <= allowed, got
    assert got == allowed, got
assert 'sorryAx' not in text
assert 'declaration uses `sorry`' not in text
for name in ['FullRaySelmer.lean', 'Inspect.lean']:
    source = (D/name).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                         source, re.M), name
print('M8_FULL_RAY_SELMER_REPLAY_OK: 14 principal reports, standard axioms only.')
PY

sha256sum FullRaySelmer.lean Inspect.lean replay.sh \
  "$AWAY/DyadicIntegralKernel.lean" "$AWAY/AwayTwoIntegralKernel.lean" \
  "$AWAY/AwayTwoDuality.lean" "$AWAY/AwayTwoGroupRing.lean" \
  "$AWAY/AwayTwoFitting.lean" "$AWAY/LayerAwayTwo.lean" \
  "$DUAL/FullDualFitting.lean" > sources.sha256
{
  printf 'TREE_revision %s\n' "$(git -C "$TREE" rev-parse HEAD)"
  printf 'REPO_revision %s\n' "$(git -C "$ROOT" rev-parse HEAD)"
  printf 'MATHLIB_revision %s\n' "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)"
  printf 'DEDEKIND_ZETA_revision %s\n' "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)"
} >> sources.sha256
{
  "$ELAN" run "$TC" lean --version
  cat "$WORK/logs/compile-times.log"
  printf 'M8_FULL_RAY_SELMER_REPLAY_OK: 14 principal reports, standard axioms only.\n'
} > replay.log
cat sources.sha256
cat replay.log
