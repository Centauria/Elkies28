#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
M5="$ROOT/.scratch/dk-sw-m5-independent"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
"$ELAN" run "$TC" lean --version > "$HERE/build/toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = \
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = \
  15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
for module in RealPlaceFullRayTransport FullRayGroupRingTransport; do
  test -s "$M5/$module.olean"
done
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*) echo 'REFUSED old Lean path' >&2; exit 2;; esac
cd "$HERE"
printf '%s\n' "$LP" > build-lean-path.txt
mkdir -p build
printf 'queued %s\n' "$(date -u +%FT%TZ)" > build/compile-times.log
set +e
(flock 9
  printf 'started %s\n' "$(date -u +%FT%TZ)" >> build/compile-times.log
  env -u LEAN_PATH LEAN_PATH="$HERE/build:$M5:$LP" "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
    -R "$HERE" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/build/RealPlaceFullRayTransport.olean" \
    "$HERE/RealPlaceFullRayTransport.lean"
  status=$?
  printf 'finished %s status=%s\n' "$(date -u +%FT%TZ)" "$status" >> build/compile-times.log
  exit "$status"
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > build/RealPlaceFullRayTransport.normalized.log 2>&1
status=$?
set -e
cat build/compile-times.log >> build/RealPlaceFullRayTransport.normalized.log
cat build/RealPlaceFullRayTransport.normalized.log
if [ "$status" -ne 0 ]; then exit "$status"; fi
test -s build/RealPlaceFullRayTransport.olean
python3 - <<'PY' > build/axiom-audit.log
from pathlib import Path
import re
D=Path('.')
text=(D/'build/RealPlaceFullRayTransport.normalized.log').read_text()
rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
assert len(rows)==5, len(rows)
allowed={'propext','Classical.choice','Quot.sound'}
for row in rows:
    got={a.strip() for a in row.split(',')}
    assert got <= allowed, got
assert not re.search(r'sorryAx|declaration uses sorry|\berror(?:\(|:)',text,re.I)
source=(D/'RealPlaceFullRayTransport.lean').read_text()
assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',source,re.M)
print('NORMALIZED_DUAL_REPLAY_OK: 5 standard-axiom reports; clean rebuild.')
PY
cat build/axiom-audit.log
sha256sum RealPlaceFullRayTransport.lean \
  "$M5/RealPlaceFullRayTransport.olean" "$M5/FullRayGroupRingTransport.olean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/RayTransport/RealPlaceFullRayTransport.lean" \
  > sources.sha256
cat build/axiom-audit.log >> build/RealPlaceFullRayTransport.normalized.log
