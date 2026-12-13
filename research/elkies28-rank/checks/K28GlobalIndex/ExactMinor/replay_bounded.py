#!/usr/bin/env python3
"""Verify a current-source signed FullData matrix and emit/build one real column.

Use Python 3.12; no packages or uv are needed. INPUTS contains v2minor.ids,
inact64.ops and dixon-extra4-full.cert from the delivered input archive. MATRIX
must be the independently checked actual.sparse (or source.sparse). OUTPUT must
be a new directory under this checkout's .scratch/.
"""
from __future__ import annotations
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs', type=Path)
    p.add_argument('matrix', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    out = args.output.resolve()
    if not out.is_relative_to(ROOT / '.scratch'):
        p.error('OUTPUT must be a new directory under .scratch/')
    subprocess.run([sys.executable, '-B', str(HERE / 'K28BoundedColumnProof.py'),
        '--data', str(args.inputs), '--matrix', str(args.matrix),
        '--out', str(out / 'generated')], cwd=ROOT, check=True)
    print('BOUNDED_LEAN_CHECK=starting', flush=True)
    subprocess.run(['lake', 'env', 'lean', '-j1', str(out / 'generated/BoundedColumn.lean')],
        cwd=ROOT, check=True)
    print('BOUNDED_LEAN_CHECK=passed')
    print('GLOBAL_INDEX_AND_CLASS_NUMBER=NOT_CHECKED')


if __name__ == '__main__':
    main()
