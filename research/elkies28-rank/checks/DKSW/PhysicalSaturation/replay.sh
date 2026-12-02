#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel)
SRC="$ROOT/.scratch/dk-sw-layer-36/source"
M3="$ROOT/.ultramath/smx5gtn16/m3"
M7="$ROOT/.ultramath/smx4zbdnr/m7"
R22="$ROOT/research/elkies28-rank/checks/DKSW/DirectAnnihilation"
R28="$ROOT/research/elkies28-rank/checks/DKSW/SplitSaturated"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0

cd "$HERE"
"$ELAN" run "$TC" lean --version | tee Toolchain.log
LP=$(cd "$SRC" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)
case ":$LP:" in *':/opt/mathlib/'*|*':/opt/lean/'*)
  echo 'REFUSED wrong Lean path' >&2; exit 2;;
esac
export LEAN_PATH="$M3:$M7:$LP"

# Check the accepted dependency bytes before reusing their checked objects.
cmp "$M3/SaturatedDyadicUnits.lean" "$R28/SaturatedDyadicUnits.lean"
for name in IntegralMinusInjection DirectMinusAnnihilation SplitSignedCoefficients; do
  cmp "$M7/$name.lean" "$R22/$name.lean"
  test -s "$M7/$name.olean"
done
test -s "$M3/SaturatedDyadicUnits.olean"
echo '42497145ff3fe152950db7419dab7362d32a658b8c8678aa64e53554f2cfe5f9  '"$M3/SaturatedDyadicUnits.lean" | sha256sum -c -
echo '91f68807e644e93291a73618592e33cff554275b1941ecdaf2e21d07ff890353  '"$M7/IntegralMinusInjection.lean" | sha256sum -c -
echo '2b838b25d83e8b7035285141dbbe534bb17c5a7c3d8b5769b10329c7e21066f0  '"$M7/DirectMinusAnnihilation.lean" | sha256sum -c -
echo '9203dc4d92d9bc6b566a17b88f0de2daaf47554f08230e97b4c39b27d226499a  '"$M7/SplitSignedCoefficients.lean" | sha256sum -c -

rm -f PhysicalSaturation.olean PhysicalSaturation.log
(
  flock 9
  /usr/bin/time -v "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
    -R "$HERE" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 \
    -Dpp.unicode.fun=true -o PhysicalSaturation.olean PhysicalSaturation.lean
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" >PhysicalSaturation.log 2>&1 || {
  status=$?
  cat PhysicalSaturation.log
  exit "$status"
}
test -s PhysicalSaturation.olean
cat PhysicalSaturation.log

python3 - <<'PY'
from pathlib import Path
import re
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
log = Path('PhysicalSaturation.log').read_text()
rows = re.findall(r'depends on axioms: \[(.*?)\]', log, re.S)
assert len(rows) == 4, len(rows)
for row in rows:
    got = {a.strip() for a in row.split(',')}
    assert got <= allowed, got
assert not re.search(r'sorryAx|\berror(?:\(|:)', log, re.I)
src = Path('PhysicalSaturation.lean').read_text()
assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',
                     src, re.M)
print('M1_REPLAY_OK: 2^(s+4) saturation and literal DKSW units through b=s+4; 4 standard-axiom reports.')
PY

REL=$(realpath --relative-to="$ROOT" "$HERE")
cd "$ROOT"
sha256sum "$REL/PhysicalSaturation.lean" "$REL/replay.sh" \
  .ultramath/smx5gtn16/m3/SaturatedDyadicUnits.lean \
  .ultramath/smx4zbdnr/m7/IntegralMinusInjection.lean \
  .ultramath/smx4zbdnr/m7/DirectMinusAnnihilation.lean \
  .ultramath/smx4zbdnr/m7/SplitSignedCoefficients.lean \
  > "$HERE/ReplaySources.sha256"
