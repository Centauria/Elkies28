#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel)
SRC="$ROOT/.scratch/dk-sw-layer-36/source"
M7="$ROOT/.ultramath/smx4zbdnr/m7"
R22="$ROOT/research/elkies28-rank/checks/DKSW/DirectAnnihilation"
ELAN="$HOME/.elan/bin/elan"
TOOLCHAIN=leanprover/lean4:v4.36.0

cd "$HERE"
"$ELAN" run "$TOOLCHAIN" lean --version | tee Toolchain.log
LP=$(cd "$SRC" && env -u LEAN_PATH "$ELAN" run "$TOOLCHAIN" lake env printenv LEAN_PATH)
case ":$LP:" in *':/opt/mathlib/'*|*':/opt/lean/'*)
  echo 'REFUSED wrong Lean path' >&2; exit 2;;
esac
export LEAN_PATH="$HERE:$M7:$LP"

# The three R22 modules are accepted dependencies.  Reuse their existing
# objects, but require that both retained copies have the exact accepted bytes.
for name in IntegralMinusInjection DirectMinusAnnihilation SplitSignedCoefficients; do
  cmp "$M7/$name.lean" "$R22/$name.lean"
  test -s "$M7/$name.olean"
done
echo '91f68807e644e93291a73618592e33cff554275b1941ecdaf2e21d07ff890353  '"$M7/IntegralMinusInjection.lean" | sha256sum -c -
echo '2b838b25d83e8b7035285141dbbe534bb17c5a7c3d8b5769b10329c7e21066f0  '"$M7/DirectMinusAnnihilation.lean" | sha256sum -c -
echo '9203dc4d92d9bc6b566a17b88f0de2daaf47554f08230e97b4c39b27d226499a  '"$M7/SplitSignedCoefficients.lean" | sha256sum -c -

rm -f SaturatedDyadicUnits.olean
(
  flock 9
  /usr/bin/time -v "$ELAN" run "$TOOLCHAIN" lean -j 1 --tstack=400000 \
    -R "$HERE" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
    -Dpp.unicode.fun=true -o SaturatedDyadicUnits.olean \
    SaturatedDyadicUnits.lean
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > SaturatedDyadicUnits.log 2>&1 || {
  status=$?
  cat SaturatedDyadicUnits.log
  exit "$status"
}
test -s SaturatedDyadicUnits.olean
cat SaturatedDyadicUnits.log

python3 - <<'PY'
from pathlib import Path
import re
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
log = Path('SaturatedDyadicUnits.log').read_text()
rows = re.findall(r'depends on axioms: \[(.*?)\]', log, re.S)
assert len(rows) == 7, len(rows)
for row in rows:
    got = {a.strip() for a in row.split(',')}
    assert got <= allowed, got
assert not re.search(r'sorryAx|\berror(?:\(|:)', log, re.I)
src = Path('SaturatedDyadicUnits.lean').read_text()
assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                     src, re.M)
print('M3_REPLAY_OK: literal split/saturated DKSW units; 7 standard-axiom reports.')
PY

REL=$(realpath --relative-to="$ROOT" "$HERE")
cd "$ROOT"
sha256sum "$REL/SaturatedDyadicUnits.lean" "$REL/replay.sh" \
  .ultramath/smx4zbdnr/m7/IntegralMinusInjection.lean \
  .ultramath/smx4zbdnr/m7/DirectMinusAnnihilation.lean \
  .ultramath/smx4zbdnr/m7/SplitSignedCoefficients.lean \
  > "$HERE/ReplaySources.sha256"
