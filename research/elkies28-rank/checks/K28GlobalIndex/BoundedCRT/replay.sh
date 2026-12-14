#!/usr/bin/env bash
# BOUNDED_TWO_PRIME_REVIEW: cache and fresh-native are equally accepted, every
# supplied primitive is strictly parsed, optional complete packed current check.
# No src/txn generated from this script. Output must be new (NO OVERWRITE).
set -euo pipefail
if [[ $# -lt 7 ]]; then
  echo "USAGE: $0 ROOT RECEIPT_P1000000007 RECEIPT_P1000000009 PRIMITIVE OUT --row-ids ROW_IDS | --verify-current-literal" >&2
 echo "See README.md and --help for all required filenames / runtime source modes." >&2
 exit 64
fi
ROOT="$1"
RECEIPT0="$2"
RECEIPT1="$3"
PRIMITIVE="$4"
OUT="$5"
shift 5
# Unless --verify-current-literal with its own packed current ID decoder is given,
# the sixth argument must be the actual complete K28ROWS1 file:
python="python"
while [[ $# -gt 0 ]]; do
 case "$1" in
  --python)
   python="$2"; shift 2 ;;
  --verify-current-literal)
   python_literal="yes"; args+=("$1"); shift ;;
  --row-ids)
   row_ids_supplied=1; args+=("$1" "$2"); shift 2 ;;
  *) args+=("$1"); shift ;;
 esac
done
if [[ "${row_ids_supplied:-}" != 1 && "${python_literal:-}" != "yes" ]]; then
 echo "SUPPLY --row-ids ACTUAL_K28ROWS1 OR --verify-current-literal" >&2
 exit 64
fi
if [[ "${python_literal:-}" == yes && "${row_ids_supplied:-}" == 1 ]]; then
 echo "Choose only one complete row ID source (current literal checks both its own IDs and primitive)." >&2
 exit 64
fi
if [[ "$python" == "python" && -x "$ROOT/.venv/Scripts/python.exe" ]]; then
 python="$ROOT/.venv/Scripts/python.exe"
elif [[ "$python" == "python" && -x "$ROOT/.venv/bin/python" ]]; then
 python="$ROOT/.venv/bin/python"
fi
"$python" -B "$ROOT/research/elkies28-rank/checks/K28GlobalIndex/BoundedCRT/bounded_crt.py" \
 --receipt-first "$RECEIPT0" --receipt-second "$RECEIPT1" \
 --primitive "$PRIMITIVE" --private-output "$OUT" \
  --strict-quotient-bound 2097152 --q-is-integer-from-external-quotient-theorem "$@"
