#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
cd "$TREE"
LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
cd "$HERE"
for name in AuxiliaryAttachmentRoute AuxiliaryConeRoute; do
  rm -f "$HERE/$name.olean"
  (flock 9; env -u LEAN_PATH LEAN_PATH="$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE" \
    -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/$name.olean" "$HERE/$name.lean") \
    9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$HERE/$name.log" 2>&1
  test -s "$HERE/$name.olean"
done
python3 - <<'PY'
from pathlib import Path
import re
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, count in [('AuxiliaryAttachmentRoute', 4), ('AuxiliaryConeRoute', 2)]:
    text = Path(name + '.log').read_text()
    rows = re.findall(r'depends on axioms: \[(.*?)\]', text, re.S)
    assert len(rows) == count, (name, len(rows))
    for row in rows:
        assert {x.strip() for x in row.split(',')} <= allowed, (name, row)
    assert not re.search(r'sorryAx|\berror(?:\(|:)', text, re.I), name
    source = Path(name + '.lean').read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b', source, re.M), name
print('M1_AUXILIARY_ROUTE_OK: six standard-axiom reports, including the actual cyclic cone.')
PY
sha256sum AuxiliaryAttachmentRoute.lean AuxiliaryAttachmentRoute.olean AuxiliaryAttachmentRoute.log \
  AuxiliaryConeRoute.lean AuxiliaryConeRoute.olean AuxiliaryConeRoute.log > route-sources.sha256
