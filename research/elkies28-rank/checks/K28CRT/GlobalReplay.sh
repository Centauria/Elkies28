#!/usr/bin/env bash
# LEGACY FORWARDER -- no Linux production launch, no WSL use.
# Current supported public entry is native Windows CPython GlobalReplay.py.
# The historical Linux producer (crt_minor.py + crt_campaign.py) belongs to
# an explicitly selected POSIX environment, not this bounded receipt verifier.
#
# This file is intentionally a harmless cross-platform locator for read-only
# Python arithmetic selftest. It does NOT call wsl.exe, bash subprocesses,
# compile an executable, read receipts without an absolute operator campaign,
# or represent any partial campaign as complete.
#
# Under native Windows prefer: py/python -B GlobalReplay.py --selftest.
# Call this script with only --selftest in a system that already supplies
# Python and chooses to execute a .sh manually. No replay is authorised by it.
set -eu
if [ "$#" -ne 1 ] || [ "$1" != '--selftest' ]; then
    printf '%s\n' 'This legacy locator performs only the arithmetic selftest.' >&2
    printf '%s\n' 'Use native Windows CPython -B GlobalReplay.py --selftest or explicit create/receipts/verify arguments.' >&2
    exit 1
fi
exec python3 -B "$(dirname "$0")/GlobalReplay.py" --selftest
