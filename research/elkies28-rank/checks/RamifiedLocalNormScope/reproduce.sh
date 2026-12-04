#!/usr/bin/env bash
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
cd "$HERE"
export LEAN_PATH="$ROOT/.scratch/descent-export:$ROOT/research/elkies28-rank/formal:${LEAN_PATH:-}"

printf 'scope: one Lean source, then the read-only split-coverage parser\n'
printf 'external: D_K identification and split3 rows; no field-specific import from this parser\n'
if rg -n '\b(sorry|admit|native_decide)\b|^[[:space:]]*(axiom|opaque)[[:space:]]' RamifiedLocalNormScope.lean; then
  printf 'forbidden proof construct found\n' >&2
  exit 1
fi
printf 'command: sha256sum sources and split3 input\n'
sha256sum RamifiedLocalNormScope.lean verify_local_norm_scope.py \
  "$ROOT/research/elkies28-rank/checks/LeadRankCert/split3.stdout"
printf 'command: lean -o RamifiedLocalNormScope.olean RamifiedLocalNormScope.lean\n'
lean -o RamifiedLocalNormScope.olean RamifiedLocalNormScope.lean
printf 'command: python3 verify_local_norm_scope.py\n'
python3 verify_local_norm_scope.py
printf 'REPRODUCE_OK\n'
