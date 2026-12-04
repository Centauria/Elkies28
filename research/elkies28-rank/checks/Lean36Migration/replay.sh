#!/usr/bin/env bash
# Replay only the two migrated bounded modules; do not rebuild dependencies.
set -uo pipefail
HERE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(git -C "$HERE" rev-parse --show-toplevel) || exit $?
PIN="$ROOT/.scratch/dk-sw-layer-36/source"
TC=leanprover/lean4:v4.36.0
ELAN="$HOME/.elan/bin/elan"
OUT=${1:-"$ROOT/.scratch/elkies-lean36-tracked-receipts"}
case "$OUT" in
  "$ROOT"/.scratch/*) ;;
  *) printf 'Output must be a distinct project-local .scratch directory\n' >&2; exit 64 ;;
esac
if test -e "$OUT"; then
  printf 'Refusing to overwrite replay receipts: %s\n' "$OUT" >&2
  exit 64
fi
mkdir -p "$OUT"
LP=$(cd "$PIN" && env -u LEAN_PATH "$ELAN" run "$TC" lake env printenv LEAN_PATH) || exit $?
case ":$LP:" in
  *:/opt/mathlib/*|*:/opt/lean/*)
    printf 'Rejected non-pinned library path\n' >&2
    exit 65
    ;;
esac
{
  printf 'source revision: '
  git -C "$ROOT" rev-parse HEAD
  "$ELAN" run "$TC" lean --version
  printf 'LEAN_PATH=%s\n' "$LP"
  sha256sum "$ROOT/research/elkies28-rank/formal/ClassCountIndexReduction.lean" \
    "$ROOT/research/elkies28-rank/checks/LowerBoundLocal.lean"
} > "$OUT/environment.txt"
status=0
while IFS='|' read -r name source; do
  if (flock 9; env -u LEAN_PATH LEAN_PATH="$LP" "$ELAN" run "$TC" \
      lean -j1 --tstack=400000 -o "$OUT/$name.olean" "$ROOT/$source") \
      9>"$ROOT/.scratch/dk-sw-layer-36/compile.lock" \
      > "$OUT/$name.log" 2>&1; then
    rc=0
  else
    rc=$?
  fi
  printf '%s\t%s\n' "$name" "$rc" | tee -a "$OUT/status.tsv"
  if test "$rc" -ne 0; then
    status=$rc
    break
  fi
done <<'TARGETS'
ClassCountIndexReduction|research/elkies28-rank/formal/ClassCountIndexReduction.lean
LowerBoundLocal|research/elkies28-rank/checks/LowerBoundLocal.lean
TARGETS
exit "$status"
