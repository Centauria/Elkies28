#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
REPO=$(cd -- "$ROOT/../../.." && pwd)
export LEAN_PATH="$ROOT:$REPO/.scratch/descent-export:${LEAN_PATH:-}"
(
  cd "$REPO/research/elkies28-rank/formal"
  lean -o "$ROOT/Elkies28TwoTorsion.olean" Elkies28TwoTorsion.lean
) > "$ROOT/Elkies28TwoTorsion.replay.log" 2>&1
lean -o "$ROOT/LocalNormRankOne.olean" "$ROOT/LocalNormRankOne.lean" \
  > "$ROOT/LocalNormRankOne.replay.log" 2>&1
sha256sum \
  "$ROOT/LocalNormRankOne.lean" \
  "$REPO/research/elkies28-rank/formal/Elkies28TwoTorsion.lean" \
  "$ROOT/LocalNormRankOne.olean" \
  "$ROOT/Elkies28TwoTorsion.olean" \
  > "$ROOT/SHA256SUMS.replay"
cat "$ROOT/LocalNormRankOne.replay.log"
cat "$ROOT/SHA256SUMS.replay"
