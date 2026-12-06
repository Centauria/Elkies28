#!/usr/bin/env bash
set -u -o pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-finite-index-saturation-replay-v1"}
case "$OUT" in "$ROOT"/.scratch/*|"$HERE"/verification/*) ;; *) echo 'REPLAY_OUT must be under repo .scratch or package verification' >&2; exit 63;; esac
[ ! -e "$OUT/status.tsv" ] || { echo 'replay output already exists; choose a fresh REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
( cd "$HERE" && sha256sum -c SOURCE.sha256 ) >"$OUT/logs/source-check.log" 2>&1 || { cat "$OUT/logs/source-check.log"; exit 65; }
( cd "$HERE" && sha256sum -c ADOPTED.sha256 && sha256sum -c "$HERE/m8/DEPENDENCIES.sha256" ) >"$OUT/logs/dependency-check.log" 2>&1 || { cat "$OUT/logs/dependency-check.log"; exit 66; }
if rg -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$HERE/K28FiniteIndexSaturation.lean"; then
  echo 'forbidden declaration or proof mechanism' >&2
  exit 67
fi
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo "wrong LEAN_PATH entry count: $N" >&2; exit 68; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'REFUSED /opt fallback' >&2; exit 69;; esac
ORD="$ROOT/.scratch/elkies28-smxb9nm13-m4-review/fresh-v3/oleans"
PRIN="$ROOT/.scratch/k28-principal-relations-canonical-v1/out"
FULL="$ROOT/.scratch/review-elkies28-final/own-replay/olean"
BDF="$ROOT/.scratch/bdf-localization-replay-v2/out"
REL="$ROOT/.scratch/k28-relation-producers-replay-v1/out"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
KRIT="$ROOT/.scratch/elkies28-smxb9nm13-m8-review/independent-verification/out"
M8="$ROOT/.ultramath/smxbzai3k/m8/verification/replay2/out"
{
  "$ELAN" run "$TC" lean --version
  printf 'BEGIN_UTC=%s\n' "$(date -u +%FT%TZ)"
  printf 'FRESH_MODULE=K28FiniteIndexSaturation\n'
  printf 'ADOPTED_M8_SOURCE_AND_OLEAN=%s\n%s\n' "$M8/K28OrdinarySemanticCompat.olean" "$ROOT/.ultramath/smxbzai3k/m8/K28OrdinarySemanticCompat.lean"
  printf 'ADOPTED_ACCEPTED_CACHES_NOT_FRESH=%s\n%s\n%s\n%s\n%s\n%s\n%s\n' "$ORD" "$PRIN" "$FULL" "$BDF" "$REL" "$CORE" "$KRIT"
  printf 'LEGACY_RANKBRIDGE_OLEAN_NOT_IMPORTED=avoids LowerBoundLocal/TauCeti collision\n'
  printf 'LEAN_PATH_BASE_ENTRIES=%s\n%s\n' "$N" "$LP"
  cat "$HERE/SOURCE.sha256" "$HERE/ADOPTED.sha256"
} >"$OUT/environment.txt"
: >"$OUT/status.tsv"
START=$(date -u +%FT%TZ)
if ( flock 9; printf 'LOCK_ACQUIRED_UTC=%s\n' "$(date -u +%FT%TZ)" >&2; env -u LEAN_PATH LEAN_PATH="$OUT/out:$M8:$ORD:$PRIN:$FULL:$BDF:$REL:$CORE:$KRIT:$LP" \
  "$ELAN" run "$TC" lean -j1 --tstack=400000 \
  -o "$OUT/out/K28FiniteIndexSaturation.next.olean" "$HERE/K28FiniteIndexSaturation.lean" \
) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" >"$OUT/logs/K28FiniteIndexSaturation.log" 2>&1; then RC=0; else RC=$?; fi
printf '%s\t%s\tK28FiniteIndexSaturation\t%s\n' "$START" "$(date -u +%FT%TZ)" "$RC" >>"$OUT/status.tsv"
cat "$OUT/logs/K28FiniteIndexSaturation.log"
[ "$RC" -eq 0 ] || exit "$RC"
mv "$OUT/out/K28FiniteIndexSaturation.next.olean" "$OUT/out/K28FiniteIndexSaturation.olean"
python3 - "$OUT" 6 <<'PY'
from pathlib import Path
import re, json, sys
out = Path(sys.argv[1])
text = (out/'logs'/'K28FiniteIndexSaturation.log').read_text()
pat = r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
reports = []
for m in re.finditer(pat, text):
    axioms = [] if m[3] is None else [x.strip() for x in m[3].split(',') if x.strip()]
    reports.append({'name': m[1], 'axioms': axioms})
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
bad = [r for r in reports if not set(r['axioms']) <= allowed]
assert len(reports) == int(sys.argv[2]), (len(reports), sys.argv[2], reports)
assert not bad, bad
(out/'axioms.json').write_text(json.dumps({
    'count': len(reports), 'allowed': sorted(allowed),
    'unexpected': bad, 'reports': reports}, indent=2)+'\n')
print('AXIOMS_OK', len(reports), 'standard-only reports')
PY
RC=$?
[ "$RC" -eq 0 ] || exit "$RC"
sha256sum "$HERE/K28FiniteIndexSaturation.lean" "$OUT/out/K28FiniteIndexSaturation.olean" >"$OUT/Receipt.sha256"
printf 'END_UTC=%s\nSCOPE=actual-literal finite-index saturation criterion only; no generation, all-row relation, class-number, F2-kernel, or unconditional exactness claim\n' \
  "$(date -u +%FT%TZ)" >"$OUT/finished.txt"
printf 'REPLAY_OK: actual K28 finite-index saturation theorem compiled; its two mathematical certificate inputs remain explicit.\n'
