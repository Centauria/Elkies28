#!/usr/bin/env python3
"""Private second implementation: one CRT projection and independent LU.

Usage: crt_one.py RUN CAMPAIGN INDEX PRIME MATRIX ROW_IDS OPS.
The caller explicitly supplies all inputs. This script reserves its prime and
then uses the exact same arithmetic/receipt implementation as FlintLane.py;
it neither creates a campaign nor starts a full prime sweep.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

import FlintLane


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    parser.add_argument('campaign', type=Path)
    parser.add_argument('index', type=int)
    parser.add_argument('prime', type=int)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('row_ids', type=Path)
    parser.add_argument('ops', type=Path)
    args = parser.parse_args()
    if args.index < 0 or args.prime <= 2:
        parser.error('invalid index/prime')
    reservation = args.run / 'reservations' / f'{args.prime:07d}.txt'
    reservation.parent.mkdir(exist_ok=True)
    try:
        fd = reservation.open('xb')
    except FileExistsError:
        raise RuntimeError(f'prime already reserved: {reservation}')
    with fd:
        fd.write(f'index={args.index} source=crt_one.py\n')
    try:
        sys.argv = ['FlintLane.py', str(args.run), str(args.campaign), str(args.index % 8),
                    str(args.matrix), str(args.row_ids), str(args.ops), '--p', str(args.prime)]
        FlintLane.main()
    except BaseException:
        if reservation.exists():
            reservation.unlink()
        raise


if __name__ == '__main__':
    main()
