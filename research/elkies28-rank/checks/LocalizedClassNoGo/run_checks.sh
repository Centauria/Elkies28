#!/usr/bin/env bash
set -euo pipefail

ROOT="$(realpath ../../..)"
export LEAN_PATH="$PWD:$ROOT/.scratch/descent-export:${LEAN_PATH:-}"

cat > commands.log <<EOF
Working directory: $PWD
Lean: $(lean --version)
LEAN_PATH=$LEAN_PATH
1: lean -o LocalizedClassNoGo.olean LocalizedClassNoGo.lean
2: lean ConsumerCheck.lean
3: python3 verify_small_dual.py
4: forbidden-token source scan
5: sha256sum -c SHA256SUMS
EOF

/usr/bin/time -f 'ELAPSED=%e MAXRSS_KB=%M' \
  lean -o LocalizedClassNoGo.olean LocalizedClassNoGo.lean > Lean.log 2>&1
/usr/bin/time -f 'ELAPSED=%e MAXRSS_KB=%M' \
  lean ConsumerCheck.lean > Consumer.log 2>&1
python3 verify_small_dual.py > DataAudit.log

if rg -n '\b(sorry|admit|native_decide|opaque)\b|^[[:space:]]*axiom\b' \
    LocalizedClassNoGo.lean ConsumerCheck.lean; then
  echo 'FORBIDDEN_TOKEN_FOUND' | tee ForbiddenScan.log
  exit 1
else
  echo 'NO_FORBIDDEN_PLACEHOLDER_OR_SHORTCUT_TOKENS' > ForbiddenScan.log
fi

sha256sum LocalizedClassNoGo.lean ConsumerCheck.lean verify_small_dual.py \
  run_checks.sh REPORT.md > SHA256SUMS
sha256sum -c SHA256SUMS > HashCheck.log
printf 'ALL_CHECKS_PASSED\n'
