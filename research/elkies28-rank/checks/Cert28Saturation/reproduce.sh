#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=.:../../../.scratch/descent-export:${LEAN_PATH:-}
sha256sum -c SHA256SUMS
lean -o Elkies28F2HalfSaturation_M3.olean Elkies28F2HalfSaturation_M3.lean \
  > Replay.HalfSaturation.log 2>&1
lean -o Cert28Saturation.olean Cert28Saturation.lean > Replay.Cert28Saturation.log 2>&1
lean Cert28SaturationAudit.lean > Replay.Audit.log 2>&1
sha256sum -c SHA256SUMS
cat Replay.Audit.log
