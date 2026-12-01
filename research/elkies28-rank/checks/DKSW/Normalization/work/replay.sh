#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
TREE="$ROOT/.scratch/dk-sw-layer-36/source"; ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
cd "$TREE"; LP="$(env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)"
cd "$ROOT"; : > "$HERE/replay.log"
rm -rf "$HERE/oleans/New"
cp -as "$TREE/.lake/build/lib/lean/New/." "$HERE/oleans/New/"
echo 'INDEPENDENT REBUILD upstream RitterWeissArchJoinLayer' | tee -a "$HERE/replay.log"
(flock 9; env -u LEAN_PATH LEAN_PATH="$LP" "$ELAN" run "$TC" lean \
  -j 1 --tstack=400000 -R "$TREE/lean" -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
  -o "$HERE/oleans/RitterWeissArchJoinLayer.review.olean" \
  "$TREE/lean/New/Congruences/FirstOrder/RitterWeissArchJoinLayer.lean") \
  9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$HERE/RitterWeissArchJoinLayer.review.log" 2>&1 || {
    status=$?; cat "$HERE/RitterWeissArchJoinLayer.review.log" | tee -a "$HERE/replay.log"; exit "$status"; }
mv "$HERE/oleans/RitterWeissArchJoinLayer.review.olean" \
  "$HERE/oleans/New/Congruences/FirstOrder/RitterWeissArchJoinLayer.olean"
cat "$HERE/RitterWeissArchJoinLayer.review.log" | tee -a "$HERE/replay.log"
for name in DyadicNormalization ArchimedeanNormalization; do
  echo "INDEPENDENT REBUILD $name" | tee -a "$HERE/replay.log"
  rm -f "$HERE/$name.olean"
  (flock 9; env -u LEAN_PATH LEAN_PATH="$HERE/oleans:$LP" "$ELAN" run "$TC" lean \
    -j 1 --tstack=400000 -R "$HERE" -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
    -o "$HERE/$name.olean" "$HERE/$name.lean") \
    9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$HERE/$name.review.log" 2>&1 || {
      status=$?; cat "$HERE/$name.review.log" | tee -a "$HERE/replay.log"; exit "$status"; }
  test -s "$HERE/$name.olean"
  cp "$HERE/$name.olean" "$HERE/oleans/$name.olean"
  cat "$HERE/$name.review.log" | tee -a "$HERE/replay.log"
done
python3 - "$HERE" >> "$HERE/replay.log" <<'PY'
from pathlib import Path
import re,sys
D=Path(sys.argv[1]); allowed={'propext','Classical.choice','Quot.sound'}
rows=[]
for n in ['DyadicNormalization','ArchimedeanNormalization']:
    text=(D/f'{n}.review.log').read_text()
    got=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
    assert len(got)==6,(n,len(got))
    rows += [(n,row) for row in got]
    assert not re.search(r'sorryAx|\berror(?:\(|:)',text,re.I),n
    source=(D/f'{n}.lean').read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',source,re.M),n
assert len(rows)==12,len(rows)
for n,row in rows: assert {a.strip() for a in row.split(',')} <= allowed,(n,row)
print('M6_INDEPENDENT_REPLAY_OK: arch source and two normalization modules; 12 standard-axiom reports.')
PY
cat "$HERE/replay.log"
sha256sum "$HERE"/*.lean "$TREE/lean/New/Congruences/FirstOrder/RitterWeissArchJoinLayer.lean" > "$HERE/review-sources.sha256"
