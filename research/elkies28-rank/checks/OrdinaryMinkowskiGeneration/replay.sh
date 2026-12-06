#!/usr/bin/env bash
set -u -o pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
BDF="$ROOT/.scratch/bdf-localization-replay-v2/out"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
SRC="$HERE/src/OrdinaryMinkowskiGeneration.lean"
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-ordinary-minkowski-generation-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
( cd "$HERE" && sha256sum -c SOURCE.sha256 )
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo "bad LEAN_PATH entry count $N" >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
case ":$LP:" in *vendor/class-field-theory*) :;; *) echo 'missing vendored CFT' >&2; exit 65;; esac
if rg --no-ignore -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$SRC"; then exit 66; fi
DEPS=(
 "$SRC"
 "$ROOT/research/elkies28-rank/checks/BDFLocalization/src/K28CubicCoverage.lean"
 "$ROOT/research/elkies28-rank/checks/BDFLocalization/src/BDFAdapter.lean"
 "$ROOT/research/elkies28-rank/checks/BDFLocalization/src/ClassRankMatrix.lean"
 "$ROOT/research/elkies28-rank/checks/BDFLocalization/src/K28Cubic.lean"
 "$ROOT/research/elkies28-rank/checks/BDFLocalization/src/TauCeti/RingTheory/ClassGroup/Basic.lean"
 "$ROOT/research/elkies28-rank/checks/BDFLocalization/src/TauCeti/RingTheory/ClassGroup/HeightOneSpectrum.lean"
 "$PIN/.lake/packages/mathlib/Mathlib/NumberTheory/NumberField/ClassNumber.lean"
 "$BDF/K28CubicCoverage.olean"
 "$BDF/BDFAdapter.olean"
 "$BDF/K28Cubic.olean"
 "$PIN/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/NumberField/ClassNumber.olean"
)
sha256sum "${DEPS[@]}" > "$OUT/dependencies.sha256" || exit $?
{
 "$ELAN" run "$TC" lean --version
 printf 'BEGIN_UTC=%s\nCOMPONENT=OrdinaryMinkowskiGeneration\nFRESH_MODULES=OrdinaryMinkowskiGeneration\n' "$(date -u +%FT%TZ)"
 printf 'Accepted dependency caches: %s and %s\n' "$BDF" "$CORE"
 printf 'BASE_LEAN_PATH_ENTRIES=%s\n%s\n' "$N" "$LP"
} > "$OUT/environment.txt"
START=$(date -u +%FT%TZ)
SECONDS=0
if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$BDF:$CORE:$LP" \
  "$ELAN" run "$TC" lean -j1 --tstack=400000 \
  -o "$OUT/out/OrdinaryMinkowskiGeneration.olean" "$SRC" ) \
  9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
  > "$OUT/logs/OrdinaryMinkowskiGeneration.log" 2>&1; then RC=0; else RC=$?; fi
END=$(date -u +%FT%TZ)
printf '%s\t%s\t%s\t%s\t%s\n' "$START" "$END" OrdinaryMinkowskiGeneration "$RC" "$SECONDS" > "$OUT/status.tsv"
cp "$OUT/status.tsv" "$OUT/environment.txt" "$OUT/dependencies.sha256" "$HERE/verification/"
cp "$OUT/logs/OrdinaryMinkowskiGeneration.log" "$HERE/verification/logs/replay.OrdinaryMinkowskiGeneration.log"
cat "$OUT/logs/OrdinaryMinkowskiGeneration.log"
[ "$RC" -eq 0 ] || exit "$RC"
python3 - "$OUT/logs/OrdinaryMinkowskiGeneration.log" <<'PY'
from pathlib import Path
import re,sys
text=Path(sys.argv[1]).read_text()
reports=[]
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text):
 ax=[] if m[3] is None else [x.strip() for x in m[3].split(',')]
 reports.append((m[1],ax))
bad=[x for x in reports if not set(x[1]) <= {'propext','Classical.choice','Quot.sound'}]
assert len(reports)==6,(len(reports),reports)
assert not bad,bad
print('AXIOMS_OK',len(reports),'standard-only reports')
PY
RC=$?
[ "$RC" -eq 0 ] || exit "$RC"
printf 'END_UTC=%s\n' "$(date -u +%FT%TZ)" > "$OUT/finished.txt"
cp "$OUT/finished.txt" "$HERE/verification/"
( cd "$HERE" && { rg --files --no-ignore src verification; printf '%s\n' README.md VERIFICATION.md MEMBER_SCOPE.md SOURCE.sha256 replay.sh; } | sort | xargs sha256sum > Receipt.sha256 && sha256sum -c Receipt.sha256 > /dev/null )
printf 'REPLAY_OK: scoped ordinary generation component; retained Fin 92638 target not closed.\n'
