#!/usr/bin/env bash
# Fresh replay of every K28 source in this component.
# Source files under src/ are self-contained except pinned Lean/Mathlib.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
LOCK="$ROOT/.scratch/dk-sw-layer-36/compile.lock"
ELAN="$HOME/.elan/bin/elan"
TC=leanprover/lean4:v4.36.0
SRC="$HERE/src"
OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-maximal-order-replay-v1"}
if [ -e "$OUT/status.tsv" ]; then
  printf 'REFUSED existing replay directory %s; choose a fresh REPLAY_OUT.\n' "$OUT" >&2
  exit 64
fi
mkdir -p "$OUT"/{out,logs}
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}')
[ "$N" -eq 14 ] || { printf 'expected 14 pinned LEAN_PATH entries, got %s\n' "$N" >&2; exit 65; }
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) echo 'REFUSED non-pinned LEAN_PATH' >&2; exit 65;; esac
if rg -n '^[[:space:]]*(axiom|opaque|unsafe|sorry|admit|native_decide)\b|External\.|implemented_by' "$SRC"/*.lean; then
  echo 'REFUSED forbidden declaration or External dependency' >&2
  exit 66
fi
{
  printf 'started_utc=%s\n' "$(date -u +%FT%TZ)"
  printf 'component=%s\n' "$HERE"
  "$ELAN" run "$TC" lean --version
  printf 'LEAN_PATH entries=%s\n%s\n' "$N" "$LP"
  printf 'Only pinned Lean/Mathlib are cached. All 13 K28 modules are fresh from this directory.\n'
  sha256sum "$SRC"/*.lean
  git -C "$ROOT/.scratch/formal-conjectures" rev-parse HEAD
} > "$OUT/environment.txt" 2>&1
printf 'started_utc\t%s\n' "$(date -u +%FT%TZ)" > "$OUT/status.tsv"
for m in BKLocalConstants PrattCertificates K28Cubic \
    K28IndexCandidates K28IndexField K28IndexAudit \
    K28MaximalOrder K28MaximalBasis K28Dyadic K28Maximality \
    K28Discriminant K28MaximalClosure K28MaximalBasisAudit; do
  start=$SECONDS
  ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$LP" "$ELAN" run "$TC" \
      lean -j1 --tstack=400000 -o "$OUT/out/$m.olean" "$SRC/$m.lean" ) \
    9>"$LOCK" > "$OUT/logs/$m.log" 2>&1
  rc=$?
  printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$m" "$rc" "$((SECONDS-start))" | tee -a "$OUT/status.tsv"
  if [ "$rc" -ne 0 ]; then
    tail -80 "$OUT/logs/$m.log"
    exit "$rc"
  fi
done
python3 - "$HERE" "$OUT" <<'PY'
from pathlib import Path
import datetime, json, re, sys
here,out=map(Path,sys.argv[1:])
allowed={'propext','Classical.choice','Quot.sound'}
def normalize(x):
    return re.sub(r'\.\{[^}]*\}$','',x.strip())
records=[]
for p in sorted((out/'logs').glob('*.log')):
    s=p.read_text()
    for name,raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s,re.S):
        ax={normalize(x) for x in raw.replace('\n',' ').split(',') if x.strip()}
        if not ax <= allowed:
            raise SystemExit(f'NONSTANDARD {p.name}: {name}: {sorted(ax)}')
        records.append({'module':p.stem,'declaration':name,'axioms':sorted(ax)})
status=(out/'status.tsv').read_text().splitlines()[1:]
assert len(status)==13,len(status)
assert all(row.split('\t')[2]=='0' for row in status),status
assert len(records)==91,len(records)
assert all('External.' not in r['declaration'] for r in records)
assert all('sorryAx' not in r['declaration'] for r in records)
for key in ('candidateIndex_eq_one','Dfield_eq_numberField_discr','discr_maximalIntBasis','discr_eq_fieldDiscr_mul_thetaIndex_sq'):
    assert any(r['declaration'].endswith(key) for r in records),key
(out/'axioms.json').write_text(json.dumps(records,indent=2)+'\n')
(out/'environment.txt').open('a').write('finished_utc='+datetime.datetime.now(datetime.timezone.utc).isoformat()+'\n')
print('K28_MAXIMAL_ORDER_REPLAY_OK: 13 fresh modules, 91 standard-only axiom reports, no ignored-source/cache dependency')
PY
rc=$?
[ "$rc" -eq 0 ] || exit "$rc"
cp "$OUT/logs/K28IndexAudit.log" "$OUT/logs/K28MaximalBasisAudit.log" "$HERE/verification/"
cp "$OUT/axioms.json" "$OUT/status.tsv" "$OUT/environment.txt" "$HERE/verification/"
printf 'SUCCESS: fresh K28 maximal-order/index proof fully replayed; 13 modules and 91 standard-only axiom reports.\n' | tee "$OUT/SUCCESS.txt" "$HERE/verification/SUCCESS.txt"
# The console stream is deliberately excluded: the caller may append final
# diagnostics after this manifest is written, making a self-hash unstable.
( cd "$HERE" && sha256sum replay.sh src/*.lean     verification/K28IndexAudit.log verification/K28MaximalBasisAudit.log     verification/axioms.json verification/status.tsv verification/environment.txt     verification/SUCCESS.txt > SHA256SUMS )
printf 'ARTIFACTS latest: OUT=%s\n' "$OUT"
