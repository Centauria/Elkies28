#!/usr/bin/env python3
"""Recompute and verify the signed K28 global-index certificate.

Usage: python replay.py AUTHENTICATED_INPUT_DIR NEW_OUTPUT_DIR
Uses only the Python standard library (repository baseline: Python 3.12).
The native Windows arithmetic driver is ReplayNativeIndex.py; this portable
entry gives an explicit error on other platforms instead of invoking a shell.
"""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys


def main() -> None:
    if len(sys.argv) not in (3, 4) or len(sys.argv) == 4 and sys.argv[3] != '--skip-bound':
        raise SystemExit(__doc__)
    if os.name != 'nt':
        raise SystemExit('the current independent dyadic-bound executable is native Windows only; '
                         'no shell/WSL fallback is implemented')
    here = Path(__file__).resolve().parent
    root = here.parents[3]
    os.environ.setdefault('K28_BLAS_THREADS', '4')
    os.environ['JULIA_NUM_THREADS'] = '1'
    os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
    raise SystemExit(subprocess.run([sys.executable, '-B', str(here/'ReplayNativeIndex.py'), *sys.argv[1:]],
                                    cwd=root, check=False).returncode)


if __name__ == '__main__':
    main()
