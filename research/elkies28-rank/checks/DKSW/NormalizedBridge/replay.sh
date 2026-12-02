#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
"$ELAN" run "$TC" lean --version | tee "$HERE/toolchain.log"
test "$(cat "$TREE/lean-toolchain")" = "$TC"
test "$(git -C "$TREE/.lake/packages/mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$TREE/.lake/packages/dedekind_zeta" rev-parse HEAD)" = 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4
LP="$(cd "$TREE" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
case ":$LP:" in *":/opt/mathlib/"*|*":/opt/lean/"*) echo 'REFUSED inherited 4.33 path' >&2; exit 1;; esac
printf '%s' "$LP" > "$HERE/pinned-lean-path.txt"

# Merge the one accepted ad-hoc LatticeCovolumes object over the current Lake
# objects without modifying either shared cache.  Current Lake objects win.
python3 - "$TREE/.lake/build/lib/lean" \
  "$ROOT/.scratch/dk-sw-zbdnr-m11/review/fullbuild" "$HERE/deps/merged" <<'PY'
from pathlib import Path
import sys
base, extra, out = map(Path, sys.argv[1:])
out.mkdir(parents=True, exist_ok=True)
for root in (base, extra):
    for src in root.rglob('*'):
        if not src.is_file():
            continue
        dst = out / src.relative_to(root)
        dst.parent.mkdir(parents=True, exist_ok=True)
        if dst.exists() or dst.is_symlink():
            if root == base:
                continue
            dst.unlink()
        dst.symlink_to(src)
PY
test -s "$HERE/deps/merged/Lib/General/NumberTheory/LatticeCovolumes.olean"
test -s "$HERE/deps/merged/New/LiteratureInputs/DyadicLValueDictionary.olean"
printf '%s\n' 'merge: current layer-36 Lake base, then m11 fullbuild extras only' > "$HERE/deps/merged/PROVENANCE.txt"
sha256sum "$ROOT/.scratch/dk-sw-zbdnr-m11/review/fullbuild/Lib/General/NumberTheory/LatticeCovolumes.olean" \
  "$TREE/.lake/build/lib/lean/New/LiteratureInputs/DyadicLValueDictionary.olean" > "$HERE/deps/merged/INPUTS.sha256"

EXTRA="$HERE:$HERE/deps:$ROOT/.scratch/dk-sw-literal-assembly:$ROOT/.scratch/dk-sw-zbdnr-m9/review:$ROOT/.scratch/dk-sw-zbdnr-m8/review:$ROOT/.scratch/dk-sw-zbdnr-m11/review:$HERE/deps/merged:$LP"
# These are single-file, -R-scoped builds, not shared heavy Lake builds.
run_lean () {
  local root="$1" out="$2" src="$3" log="$4"
  rm -f "$out" "$log"
  env LEAN_PATH="$EXTRA" "$ELAN" run "$TC" lean -j 1 --tstack=400000 \
    -R "$root" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$out" "$src" > "$log" 2>&1
  test -s "$out"
  cat "$log"
}

cmp "$ROOT/research/elkies28-rank/checks/DKSW/DKSWLocalUnitReadings.lean" "$HERE/deps/DKSWLocalUnitReadings.lean"
cmp "$ROOT/research/elkies28-rank/checks/DKSW/UnitConstruction/UnitFromPrincipalCorrection.lean" "$HERE/deps/UnitFromPrincipalCorrection.lean"
run_lean "$HERE/deps" "$HERE/deps/DKSWLocalUnitReadings.olean" "$HERE/deps/DKSWLocalUnitReadings.lean" "$HERE/deps/DKSWLocalUnitReadings.log"
run_lean "$HERE/deps" "$HERE/deps/UnitFromPrincipalCorrection.olean" "$HERE/deps/UnitFromPrincipalCorrection.lean" "$HERE/deps/UnitFromPrincipalCorrection.log"
run_lean "$HERE" "$HERE/NormalizedCoefficientIdealBridge.olean" "$HERE/NormalizedCoefficientIdealBridge.lean" "$HERE/NormalizedCoefficientIdealBridge.log"
EXTRA="$HERE:$EXTRA"
run_lean "$HERE" "$HERE/Inspect.olean" "$HERE/Inspect.lean" "$HERE/Inspect.log"

python3 - "$HERE" <<'PY'
from pathlib import Path
import re, sys
root = Path(sys.argv[1])
source = (root / 'NormalizedCoefficientIdealBridge.lean').read_text()
assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b', source, re.M)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
text = (root / 'NormalizedCoefficientIdealBridge.log').read_text()
rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
assert len(rows) == 13, len(rows)
for row in rows:
    axioms = {s.strip() for s in row.split(',')}
    assert axioms <= allowed, axioms
assert 'sorryAx' not in text and not re.search(r'\berror:', text)
inspect = (root / 'Inspect.log').read_text()
rows2 = re.findall(r'depends on axioms: \[(.*?)\]', inspect, re.S)
assert len(rows2) == 1, len(rows2)
assert {s.strip() for s in rows2[0].split(',')} <= allowed
assert 'sorry' not in inspect and not re.search(r'\berror:', inspect)
print('M8_NORMALIZED_BRIDGE_OK: 13 bridge reports plus full-signature reinspection; standard axioms only.')
PY
sha256sum "$HERE/NormalizedCoefficientIdealBridge.lean" "$HERE/Inspect.lean" \
  "$HERE/deps/DKSWLocalUnitReadings.lean" "$HERE/deps/UnitFromPrincipalCorrection.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/DKSWLocalUnitReadings.lean" \
  "$ROOT/research/elkies28-rank/checks/DKSW/UnitConstruction/UnitFromPrincipalCorrection.lean" > "$HERE/Sources.sha256"
