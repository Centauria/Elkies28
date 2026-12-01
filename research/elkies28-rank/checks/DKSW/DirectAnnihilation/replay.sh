#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel)
SRC="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TOOLCHAIN=leanprover/lean4:v4.36.0
cd "$HERE"
"$ELAN" run "$TOOLCHAIN" lean --version | tee toolchain.log
LP=$(cd "$SRC" && env -u LEAN_PATH "$ELAN" run "$TOOLCHAIN" lake env printenv LEAN_PATH)
case ":$LP:" in *':/opt/mathlib/'*|*':/opt/lean/'*) echo 'REFUSED wrong Lean path' >&2; exit 2;; esac
export LEAN_PATH="$HERE:$LP"
: > replay.log
for name in IntegralMinusInjection DirectMinusAnnihilation SplitSignedCoefficients; do
  echo "REBUILD $name" | tee -a replay.log
  rm -f "$name.olean"
  (
    flock 9
    /usr/bin/time -v "$ELAN" run "$TOOLCHAIN" lean -j 1 --tstack=400000 -R "$HERE" \
      -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -DmaxHeartbeats=4000000 -Dpp.unicode.fun=true \
      -o "$name.olean" "$name.lean"
  ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$name.Build.log" 2>&1 || {
    status=$?
    cat "$name.Build.log" | tee -a replay.log
    exit "$status"
  }
  test -s "$name.olean"
  cat "$name.Build.log" | tee -a replay.log
done
python3 - <<'PY' | tee -a replay.log
from pathlib import Path
import re
allowed={'propext','Classical.choice','Quot.sound'}
expected={'IntegralMinusInjection':9,'DirectMinusAnnihilation':11,'SplitSignedCoefficients':4}
for name,count in expected.items():
    text=Path(name+'.Build.log').read_text()
    rows=re.findall(r'depends on axioms: \[(.*?)\]',text,re.S)
    assert len(rows)==count,(name,len(rows),count)
    for row in rows:
        got={a.strip() for a in row.split(',')}
        assert got <= allowed,(name,got)
    assert not re.search(r'sorryAx|\berror(?:\(|:)',text,re.I),name
for name in expected:
    text=Path(name+'.lean').read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide)\b',text,re.M),name
print('M7_REPLAY_OK: 24 principal declarations; standard axioms only.')
PY
sha256sum IntegralMinusInjection.lean DirectMinusAnnihilation.lean SplitSignedCoefficients.lean replay.sh > result-sources.sha256
