#!/usr/bin/env python3
"""Bounded Python forwarder to a frozen run's FlintLane.py.

All paths are explicit; the old implicit campaign and shell worker are retired.
Use --posix only in a separately reviewed native POSIX environment. Otherwise
on native Windows the frozen run's pinned native executables are used. The
worker itself repeats campaign, raw-input, prime-plan and build-identity checks.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import runpy
import sys


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    parser.add_argument('campaign', type=Path)
    parser.add_argument('lane', type=int)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('rows', type=Path)
    parser.add_argument('ops', type=Path)
    parser.add_argument('--workers', type=int, default=1,
                        help='bounded actual worker count (native Windows 1..2)')
    parser.add_argument('--limit', type=int, required=True,
                        help='required finite global prime-prefix bound; no implicit full run')
    parser.add_argument('--posix', action='store_true', help='explicitly reviewed native POSIX route')
    args = parser.parse_args()
    worker = (args.run.resolve()/'FlintLane.py').resolve(strict=True)
    if not args.posix and os.name != 'nt':
        parser.error('native POSIX execution requires the explicit --posix option; no shell fallback')
    if not 1 <= args.limit <= 1381:
        parser.error('--limit must be a finite prime-prefix bound in 1..1381')
    sys.argv = [str(worker), str(args.run), str(args.campaign), str(args.lane),
                str(args.matrix), str(args.rows), str(args.ops), str(args.limit),
                '--workers', str(args.workers)]
    if args.posix:
        sys.argv.append('--posix')
    # Keep __file__ equal to the frozen worker: its own recorded hash and path
    # checks must receive that file, not a different source checkout.
    runpy.run_path(str(worker), run_name='__main__')


if __name__ == '__main__':
    main()
