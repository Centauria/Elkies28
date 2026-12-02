#!/usr/bin/env bash
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel)
SRC="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
LOCK="$ROOT/.scratch/dk-sw-layer-36/compile.lock"
cd "$HERE"
mkdir -p .build
LP=$(cd "$SRC" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH)
LEAN_ARGS=(-R . -DautoImplicit=false -DrelaxedAutoImplicit=false
  -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 --tstack=400000)
"$ELAN" run "$TC" lean --version > Verification.txt
{
  printf 'Axiom-source revision: '
  cat "$ROOT/.scratch/dk-sw-layer-36/source-revision.txt"
  printf 'Mathlib revision required by lakefile: '
  rg -A2 '^name = "mathlib"' "$SRC/lakefile.toml" | rg '^rev = '
  printf 'DedekindZeta revision required by lakefile: '
  rg -A2 '^name = "dedekind_zeta"' "$SRC/lakefile.toml" | rg '^rev = '
} >> Verification.txt
(flock 9
  env -u LEAN_PATH LEAN_PATH="$LP" "$ELAN" run "$TC" lean "${LEAN_ARGS[@]}" \
    -o .build/CuspidalIrreducibility.olean CuspidalIrreducibility.lean
) 9>"$LOCK" > CuspidalIrreducibility.replay.log 2>&1
(flock 9
  env -u LEAN_PATH LEAN_PATH=".build:$LP" "$ELAN" run "$TC" lean \
    "${LEAN_ARGS[@]}" -o .build/GeneralSelmerRibet.olean GeneralSelmerRibet.lean
) 9>"$LOCK" > GeneralSelmerRibet.replay.log 2>&1
cat CuspidalIrreducibility.replay.log GeneralSelmerRibet.replay.log
[[ $(rg -c 'depends on axioms:' CuspidalIrreducibility.replay.log) == 7 ]]
[[ $(rg -c 'depends on axioms:' GeneralSelmerRibet.replay.log) == 1 ]]
python3 -c 'import pathlib,re,sys
allowed={"propext","Classical.choice","Quot.sound"}
rows=0
for name in sys.argv[1:]:
 text=pathlib.Path(name).read_text()
 for match in re.finditer(r"depends on axioms:\s*\[([^]]*)\]",text,re.S):
  rows+=1
  got={x.strip() for x in match.group(1).replace("\n"," ").split(",") if x.strip()}
  if not got <= allowed:
   raise SystemExit(f"unexpected axioms in {name}: {sorted(got)}")
if rows != 8:
 raise SystemExit(f"expected 8 axiom rows, found {rows}")
' CuspidalIrreducibility.replay.log GeneralSelmerRibet.replay.log
if rg -n '\b(sorry|admit|axiom|native_decide|opaque|unsafe)\b' \
    CuspidalIrreducibility.lean GeneralSelmerRibet.lean; then
  printf 'forbidden construct\n' >&2
  exit 1
fi
sha256sum CuspidalIrreducibility.lean GeneralSelmerRibet.lean replay.sh RESULT.md \
  .build/CuspidalIrreducibility.olean .build/GeneralSelmerRibet.olean \
  "$SRC/lean/New/Congruences/BrumerStark/HilbertLocalizedCuspidal.lean" \
  "$SRC/lean/New/Congruences/FirstOrder/RibetLayerPresentation.lean" \
  "$SRC/lean/New/Congruences/FirstOrder/CyclicLayerRibetIndex.lean" \
  > source-hashes.sha256
{
  sha256sum CuspidalIrreducibility.replay.log GeneralSelmerRibet.replay.log
  printf 'M7_GENERAL_RIBET_OK: 8 declarations; standard axioms only; clean pinned rebuilds.\n'
} | tee -a Verification.txt
