#!/usr/bin/env bash
set -u -o pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
MAX="$ROOT/.scratch/k28-maximal-order-replay-v1/out"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-analytic-class-number-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose a new REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs" "$HERE/verification/final/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { echo "expected 14 LEAN_PATH entries, got $N" >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'forbidden /opt Lean layer' >&2; exit 65;; esac
case ":$LP:" in *dedekind_zeta/vendor/class-field-theory*) :;; *) echo 'missing vendored class-field theory' >&2; exit 65;; esac
(cd "$HERE" && sha256sum -c SOURCE.sha256) > "$OUT/source-hash-check.log" 2>&1 || { cat "$OUT/source-hash-check.log"; exit 66; }
(cd "$HERE" && python3 - "$MAX" <<'PY'
from pathlib import Path
import hashlib, sys
root = Path(sys.argv[1])
manifest = Path('DEPENDENCY_OLEANS.sha256').read_text().splitlines()
assert len(manifest) == len(set(manifest)) == 13, len(manifest)
for line in manifest:
    expected, name = line.split(None, 1)
    name = name.strip()
    assert '/' not in name and name.endswith('.olean'), name
    data = (root / name).read_bytes()
    actual = hashlib.sha256(data).hexdigest()
    assert actual == expected, (name, expected, actual)
    print(f'{actual}  MAX/{name}: OK')
PY
) > "$OUT/dependency-hash-check.log" 2>&1 || { cat "$OUT/dependency-hash-check.log"; exit 66; }
if rg --no-ignore -n --glob '*.lean' '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$HERE/src/K28AnalyticClassNumber.lean" "$HERE/src/deps/TotalRealK28.lean"; then
  echo 'forbidden declaration or proof escape in sources' >&2
  exit 66
fi
{
  "$ELAN" run "$TC" lean --version
  printf 'EXPECTED_LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9\n'
  printf 'BEGIN_UTC=%s\n' "$(date -u +%FT%TZ)"
  printf 'FRESH_MODULES=TotalRealK28 K28AnalyticClassNumber\n'
  printf 'ADOPTED_MAXIMAL_ORDER_CACHE=%s\n' "$MAX"
  printf 'ADOPTED_MAXIMAL_ORDER_MODULES=13; hashes fixed in DEPENDENCY_OLEANS.sha256\n'
  printf 'LEAN_PATH_ENTRIES=%s\n%s\n' "$N" "$LP"
  printf 'COMMIT=%s\nBRANCH=%s\n' "$(git -C "$ROOT" rev-parse HEAD)" "$(git -C "$ROOT" branch --show-current)"
  (cd "$HERE" && sha256sum src/K28AnalyticClassNumber.lean src/deps/TotalRealK28.lean replay.sh)
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
compile_one() {
  local module=$1 source=$2 start rc
  start=$(date -u +%FT%TZ); local t=$SECONDS
  if ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$MAX:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/$module.olean" "$source" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" >"$OUT/logs/$module.log" 2>&1; then rc=0; else rc=$?; fi
  printf '%s\t%s\t%s\t%s\t%s\n' "$start" "$(date -u +%FT%TZ)" "$module" "$rc" "$((SECONDS-t))" | tee -a "$OUT/status.tsv"
  cat "$OUT/logs/$module.log"
  return "$rc"
}
compile_one TotalRealK28 "$HERE/src/deps/TotalRealK28.lean" || exit $?
compile_one K28AnalyticClassNumber "$HERE/src/K28AnalyticClassNumber.lean" || exit $?
python3 - "$OUT" <<'PY'
from pathlib import Path
import json, re, sys
out = Path(sys.argv[1]); reports = []
log = (out / 'logs/K28AnalyticClassNumber.log').read_text()
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log, re.S):
    axioms = [] if m[3] is None else [x.strip() for x in m[3].replace('\n', ' ').split(',') if x.strip()]
    reports.append({'declaration': m[1], 'axioms': axioms})
bad = [r for r in reports if not set(r['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}]
assert len(reports) == 10, (len(reports), reports)
assert not bad, bad
assert len(set(r['declaration'] for r in reports)) == 10
status = (out / 'status.tsv').read_text().splitlines()
assert len(status) == 2 and all(line.split('\t')[3] == '0' for line in status), status
(out / 'axioms.json').write_text(json.dumps({'principal_reports': len(reports), 'unexpected': bad, 'reports': reports}, indent=2) + '\n')
print('AXIOMS_OK: 10 principal declarations, standard-only')
PY
rc=$?
[ "$rc" -eq 0 ] || exit "$rc"
printf 'END_UTC=%s\n' "$(date -u +%FT%TZ)" > "$OUT/finished.txt"
cp "$OUT/status.tsv" "$OUT/environment.txt" "$OUT/axioms.json" "$OUT/finished.txt" \
  "$OUT/source-hash-check.log" "$OUT/dependency-hash-check.log" "$HERE/verification/final/"
cp "$OUT/logs"/*.log "$HERE/verification/final/logs/"
(cd "$HERE" && sha256sum replay.sh SOURCE.sha256 DEPENDENCIES.txt DEPENDENCY_OLEANS.sha256 \
  src/K28AnalyticClassNumber.lean src/deps/TotalRealK28.lean \
  verification/final/status.tsv verification/final/environment.txt verification/final/axioms.json \
  verification/final/finished.txt verification/final/source-hash-check.log \
  verification/final/dependency-hash-check.log verification/final/logs/*.log README.md VERIFICATION.md > Receipt.sha256)
printf 'REPLAY_OK: exact K28 analytic class-number formula only; no class number, generation or integral exactness supplied.\n'
