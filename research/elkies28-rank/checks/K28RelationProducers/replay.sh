#!/usr/bin/env bash
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
CORE="$ROOT/.scratch/review-real-sign-fixed-v2/olean"
ELAN="$HOME/.elan/bin/elan"; TC=leanprover/lean4:v4.36.0
SRC="$HERE/src"; OUT=${REPLAY_OUT:-"$ROOT/.scratch/k28-relation-producers-replay-v1"}
[ ! -e "$OUT/status.tsv" ] || { echo 'existing status; choose new REPLAY_OUT' >&2; exit 64; }
mkdir -p "$OUT/out" "$OUT/logs"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
N=$(printf '%s' "$LP" | awk -F: '{print NF}'); [ "$N" -eq 14 ] || exit 65
case ":$LP:" in *:/opt/mathlib/*|*:/opt/lean/*) exit 65;; esac
if rg -n '^[[:space:]]*((private|protected|public)[[:space:]]+)?(axiom|opaque|unsafe)[[:space:]]+[[:alpha:]_]|^[[:space:]]*(sorry|admit|native_decide)([[:space:]]|$)|External\.|implemented_by' "$SRC"/*.lean; then exit 66; fi
{
 "$ELAN" run "$TC" lean --version
 printf 'BEGIN_UTC=%s\nLEAN_PATH entries=%s\n%s\n' "$(date -u +%FT%TZ)" "$N" "$LP"
 printf 'Fresh all specific maximal-order prime/relation modules; accepted fixed-67 core cached only. No raw-input or presentation customization.\n'
 sha256sum "$SRC"/*.lean
} > "$OUT/environment.txt"
: > "$OUT/status.tsv"
for m in K28ScalarFortyOne K28RowSixteen K28RowSixteenNorm K28RowSixteenAudit K28ScalarFortyOneAudit K28DyadicRelation K28DyadicAudit K28RawColumns59 K28RawColumns59Audit; do
 start=$SECONDS
 ( flock 9; env -u LEAN_PATH LEAN_PATH="$OUT/out:$CORE:$LP" "$ELAN" run "$TC" lean -j1 --tstack=400000 -o "$OUT/out/$m.olean" "$SRC/$m.lean" ) 9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" > "$OUT/logs/$m.log" 2>&1
 rc=$?; printf '%s\t%s\t%s\t%s\n' "$(date -u +%FT%TZ)" "$m" "$rc" "$((SECONDS-start))" | tee -a "$OUT/status.tsv"
 [ "$rc" -eq 0 ] || { tail -70 "$OUT/logs/$m.log"; exit "$rc"; }
done
python3 - "$HERE" "$OUT" <<'PY'
from pathlib import Path
import re,json,sys
here,out=map(Path,sys.argv[1:])
allowed={'propext','Classical.choice','Quot.sound'}
records=[]
for f in ['K28ScalarFortyOneAudit.log','K28RowSixteenAudit.log','K28DyadicAudit.log','K28RawColumns59Audit.log']:
 s=(out/'logs'/f).read_text()
 for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s,re.S):
  ax={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in a.replace('\n',' ').split(',') if x.strip()}
  assert ax<=allowed,(f,n,ax)
  records.append({'module':f,'declaration':n,'axioms':sorted(ax)})
assert len(records)==53,len(records)
for k in ('scalar_fortyOne_factorization','scalar_fiftyNine_factorization','span_theta_class_relation','prime9_exact_order_row16','raw_row_133646_family','raw_row_133645_additive'):
 assert any(r['declaration'].endswith(k) for r in records),k
status=(out/'status.tsv').read_text().splitlines()
assert len(status)==9 and all(x.split('\t')[2]=='0' for x in status),status
(out/'axioms.json').write_text(json.dumps(records,indent=2)+'\n')
print('K28_RELATION_PRODUCERS_REPLAY_OK: p=41,p=59,dyadic,row16 exact maximal-order semantics; 53 standard-only axiom reports')
PY
rc=$?; [ "$rc" -eq 0 ] || exit "$rc"
for f in K28ScalarFortyOneAudit.log K28RowSixteenAudit.log K28DyadicAudit.log K28RawColumns59Audit.log; do cp "$OUT/logs/$f" "$HERE/verification/"; done
cp "$OUT/axioms.json" "$OUT/status.tsv" "$OUT/environment.txt" "$HERE/verification/"
printf 'SUCCESS: p=41/p=59, dyadic and raw row semantics reproduced with real principal/class relations; not a global factor-base.\n' | tee "$OUT/SUCCESS.txt" "$HERE/verification/SUCCESS.txt"
( cd "$HERE" && sha256sum replay.sh verification/* > Receipt.sha256; find src -name '*.lean' -type f -print0 | sort -z | xargs -0 sha256sum > SOURCE.sha256 )
