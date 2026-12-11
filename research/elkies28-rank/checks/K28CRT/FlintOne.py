#!/usr/bin/env python3
"""One fresh projection and independent FLINT determinant, only below RUN.

Usage: FlintOne.py RUN INDEX PRIME MATRIX ROW_IDS OPS

This is the Python implementation of the removed FlintOne.sh. The projector
and independent FLINT engine perform the arithmetic; this script authenticates
all inputs, checks dimensions/factor, and emits exactly the legacy TSV receipt.
The caller may set the existing K28_* pins and native BLAS/LD paths explicitly.
"""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

CORE_BYTES = int(os.environ.get('K28_CORE_BYTES', '396328488'))
DIM = int(os.environ.get('K28_CORE_DIMENSION', '9954'))
RAW_RANK = int(os.environ.get('K28_RAW_RANK', '92638'))


def digest(path: Path) -> str:
    result = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            result.update(block)
    return result.hexdigest()


def expect_sha(path: Path, expected: str, label: str) -> str:
    if not path.is_file():
        raise RuntimeError(f'missing {label}: {path}')
    actual = digest(path)
    if expected and actual != expected:
        raise RuntimeError(f'ERROR {label} sha256={actual} expected={expected}')
    return actual


def env(name: str, default: str) -> str:
    return os.environ.get(name, default)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    parser.add_argument('index', type=int)
    parser.add_argument('prime', type=int)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('row_ids', type=Path)
    parser.add_argument('ops', type=Path)
    args = parser.parse_args()
    if args.index < 0 or args.prime < 3:
        parser.error('ERROR bad index/prime')
    run = args.run.resolve()
    for binary in ('flint-projector', 'export-original', 'flint-lu'):
        path = run / (binary + ('.exe' if os.name == 'nt' else ''))
        if not path.is_file():
            raise RuntimeError(f'ERROR missing executable {path}')
    projector = expect_sha(run / 'flint_lu.cpp', env('K28_FLINT_SOURCE_SHA256', ''), 'detector')
    generator = expect_sha(run / 'ExactBlockedDet.cpp', env('K28_PROJECTOR_SOURCE_SHA256', ''), 'projector')
    # These optional pins identify binaries, never trust their arithmetic.
    suffix = '.exe' if os.name == 'nt' else ''
    expect_sha(run / ('flint-projector' + suffix), env('K28_PROJECTOR_BINARY_SHA256', ''), 'projector-binary')
    expect_sha(run / ('export-original' + suffix), env('K28_EXPORT_BINARY_SHA256', ''), 'exporter-binary')
    expect_sha(run / ('flint-lu' + suffix), env('K28_FLINT_BINARY_SHA256', ''), 'flint-binary')
    if env('K28_EXPECTED_EXPORT_SHA256', ''):
        expect_sha(run / 'export_original.cpp', env('K28_EXPECTED_EXPORT_SHA256', ''), 'exporter-wrapper')
    matrix_sha = expect_sha(args.matrix, env('K28_MATRIX_SHA256', ''), 'matrix')
    rows_sha = expect_sha(args.row_ids, env('K28_ROWS_SHA256', ''), 'rows')
    ops_sha = expect_sha(args.ops, env('K28_OPS_SHA256', ''), 'ops')
    work = run / 'work' / f'{args.index}-{args.prime}'
    work.mkdir(parents=True, exist_ok=False)
    env_child = dict(os.environ, LC_ALL='C', OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1',
                     OPENBLAS_DEFAULT_NUM_THREADS='1')
    blas_home = Path(env('K28_BLAS_HOME', env('K28_INPUT_DIR', str(Path.home())) + '/openblas-local/sdk/usr'))
    lib = blas_home / 'lib' / 'x86_64-linux-gnu'
    env_child['LD_LIBRARY_PATH'] = str(lib / 'openblas-pthread') + os.pathsep + str(lib)
    if os.environ.get('LD_LIBRARY_PATH'):
        env_child['LD_LIBRARY_PATH'] += os.pathsep + os.environ['LD_LIBRARY_PATH']
    core = work / f'campaign-core-{args.prime}.bin'
    projector_bin = str(run / ('flint-projector' + suffix))
    flint_bin = str(run / ('flint-lu' + suffix))
    with (work / 'export.log').open('xb') as output:
        subprocess.run([projector_bin, str(args.matrix), str(args.prime), str(args.row_ids),
                        str(args.ops), str(work), env('K28_SLAB_WIDTH', '128'), env('K28_PANEL_WIDTH', '192')],
                       check=True, stdout=output, stderr=subprocess.STDOUT, env=env_child)
    factor = Path(str(core) + '.factor')
    if not core.is_file() or not factor.is_file() or not (work / 'export.log').stat().st_size:
        raise RuntimeError('ERROR projection failed to produce a complete core receipt')
    size = core.stat().st_size
    if size != CORE_BYTES:
        raise RuntimeError(f'ERROR bad-core-size p={args.prime} size={size} expected={CORE_BYTES}')
    factor_value = int(factor.read_text('ascii').strip())
    if factor_value not in (1, args.prime - 1):
        raise RuntimeError(f'ERROR non-sign-factor p={args.prime} factor={factor_value}')
    core_sha = digest(core)
    factor_sha = digest(factor)
    with (work / 'flint.log').open('xb') as output:
        subprocess.run([flint_bin, '--core', str(core), str(args.prime), env('K28_FLINT_THREADS', '1'), 'original'],
                       check=True, stdout=output, stderr=subprocess.STDOUT, env=env_child)
    text = (work / 'flint.log').read_text('ascii')
    pattern = (fr'SECOND_EXACT_FLINT_LU prime={args.prime} n={DIM} det=([0-9]+) rank={DIM} '
               fr'outer_factor={factor_value} algorithm=recursive threads={env("K28_FLINT_THREADS", "1")} '
               r'lu_seconds=[0-9.eE+\-]+')
    match = re.search(pattern, text)
    if not match:
        raise RuntimeError('ERROR no matching independent FLINT receipt')
    det = int(match.group(1))
    fields = [f'p={args.prime}', f'det={det}', f'rank={DIM}', f'n={DIM}', f'raw_rank={RAW_RANK}',
              f'factor={factor_value}', f'factor_sha256={factor_sha}', f'core_sha256={core_sha}',
              f'file_sha256={core_sha}', f'core_bytes={size}', f'A_sha256={matrix_sha}',
              f'rows_sha256={rows_sha}', f'ops_sha256={ops_sha}', f'source_sha256={generator}',
              f'detector_sha256={projector}', f'index={args.index}', f'original_lane={args.index % 8}']
    print('FLINT_REPLAY_V1\t' + '\t'.join(fields))
    core.unlink()
    factor.unlink()


if __name__ == '__main__':
    main()
