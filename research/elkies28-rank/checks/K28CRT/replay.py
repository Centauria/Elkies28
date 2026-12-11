#!/usr/bin/env python3
"""Read-only CRT receipt audit; no implicit modular engine is run."""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys


def main() -> None:
    os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
    here = Path(__file__).resolve().parent
    args = sys.argv[1:]
    if args and args[0] == '--help':
        print('Usage: replay.py [--replay|--selftest] [--root ROOT]\n'
              'Use VerifyCRT.py directly for explicit engine selection.')
        return
    if os.environ.get('K28CRT_FINAL') == '1':
        raise SystemExit('K28CRT_FINAL must be passed directly to VerifyCRT.py; no shell-style defaults')
    if args and args[0] == '--selftest':
        subprocess.run([sys.executable, str(here/'VerifyCRT.py'), '--selftest'], check=True)
        return
    if not args or args[0] != '--replay':
        raise SystemExit('use --help, --selftest, or --replay')
    options = args[1:]
    if not any(opt == '--root' or opt.startswith('--root=') for opt in options):
        if os.environ.get('K28CRT_ROOT'):
            options += ['--root', os.environ['K28CRT_ROOT']]
    return_code = subprocess.run([sys.executable, str(here/'VerifyCRT.py')] + options, check=False).returncode
    raise SystemExit(return_code)


if __name__ == '__main__':
    main()
