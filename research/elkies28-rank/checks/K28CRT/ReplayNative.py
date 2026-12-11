#!/usr/bin/env python3
"""Native GMP builder using the caller's Python and clang++; never WSL.
"""
from __future__ import annotations

import argparse
import datetime as dt
from pathlib import Path
import os
import subprocess
import sys


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--row-check-directory', type=Path,
        help='directory holding source.sparse, minor.ids, all.ops, extra4.cert')
    parser.add_argument('--row-inputs', type=Path, nargs=4,
        metavar=('MATRIX', 'ROWS', 'OPS', 'CERT'), help='explicit actual certificate inputs')
    parser.add_argument('--build-only', action='store_true')
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--gmp-dll', type=Path,
        default=Path.home()/'.julia'/'juliaup'/'julia-1.13.4+0.x64.w64.mingw32'/'bin'/'libgmp-10.dll')
    parser.add_argument('--build-dir', type=Path)
    args = parser.parse_args()
    if sum(bool(x) for x in (args.row_check_directory, args.build_only, args.self_test)) != 1:
        parser.error('choose exactly one of --row-check-directory, --build-only, --self-test')
    if args.row_inputs and not args.row_check_directory:
        parser.error('--row-inputs is only meaningful with --row-check-directory')
    inputs = None
    if args.row_check_directory:
        paths = args.row_inputs or [args.row_check_directory/name for name in
                                   ('source.sparse', 'minor.ids', 'all.ops', 'extra4.cert')]
        inputs = [path.resolve(strict=True) for path in paths]
    os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
    os.environ['PYTHONUTF8'] = '1'
    builder = Path(__file__).resolve().parent / 'BuildNativeGmp.py'
    # The builder and this driver use only the Python standard library.
    cmd = [sys.executable, str(builder)]
    if args.gmp_dll:
        cmd += ['--dll', str(args.gmp_dll)]
    if args.build_dir:
        cmd += ['--build-dir', str(args.build_dir)]
    if inputs:
        cmd += ['--row-inputs', *(str(path) for path in inputs)]
    start = dt.datetime.now(dt.timezone.utc).isoformat()
    print(f'NATIVE_GMP_BUILD_START UTC={start}')
    subprocess.run(cmd, check=True, env=os.environ.copy())
    print(f'NATIVE_GMP_BUILD_OK START_UTC={start} END_UTC={dt.datetime.now(dt.timezone.utc).isoformat()}')


if __name__ == '__main__':
    main()
