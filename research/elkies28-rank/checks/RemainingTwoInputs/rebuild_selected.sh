#!/usr/bin/env bash
set -u -o pipefail
cd "$(dirname "$0")"
root="$PWD/../../../research/elkies28-rank/formal"
export LEAN_PATH="$PWD/build:$PWD/../../../.scratch/descent-export:$LEAN_PATH"
: > logs/selected-build-status.tsv
overall=0
while read -r name; do
  # Avoid knowingly doubling the 6--7GB import footprint with another member.
  while pgrep -x lean >/dev/null || pgrep -x lake >/dev/null; do sleep 2; done
  printf 'BEGIN %s %s\n' "$name" "$(date -u +%FT%TZ)"
  /usr/bin/time -f 'wall=%e maxrss_kb=%M' -o "logs/$name.rebuild.time" \
    lean -j 1 --root="$root" -o "$PWD/build/$name.olean" "$root/$name.lean" \
    > "logs/$name.rebuild.log" 2>&1
  status=$?
  printf '%s\t%s\t%s\n' "$name" "$status" "$(cat "logs/$name.rebuild.time")" | tee -a logs/selected-build-status.tsv
  if [ "$status" -ne 0 ]; then overall=1; break; fi
done < audit/build-order.txt
exit "$overall"
