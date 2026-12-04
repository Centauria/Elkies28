#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:../../../.scratch/descent-export:${LEAN_PATH}"
mkdir -p checks
: > checks/exit-status.tsv
lean -j 1 -o K28PrimeThree.olean K28PrimeThree.lean > checks/K28PrimeThree.log 2>&1
printf 'K28PrimeThree\t0\n' >> checks/exit-status.tsv
lean -j 1 -o PrimeThreeLiteral.olean PrimeThreeLiteral.lean > checks/PrimeThreeLiteral.log 2>&1
printf 'PrimeThreeLiteral\t0\n' >> checks/exit-status.tsv
sha256sum K28PrimeThree.lean PrimeThreeLiteral.lean K28PrimeThree.olean PrimeThreeLiteral.olean \
  checks/K28PrimeThree.log checks/PrimeThreeLiteral.log > checks/SHA256SUMS
