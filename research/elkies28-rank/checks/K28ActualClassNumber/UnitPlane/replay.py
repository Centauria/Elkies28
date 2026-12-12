"""Fresh matrix export, independent plane verification and exact log bounds.

The caller supplies the already reviewed dixon-extra3/4 and elimination input
corpus.  Nothing is inferred about the full unit lattice or the class number.
"""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'UnitSaturation'))
from replay import PYTHON, invoke  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, required=True,
        help='RelationInput.txt, v2minor.ids, inact64.ops and both dixon certificates')
    parser.add_argument('--output', type=Path, required=True, help='a new private output directory')
    args = parser.parse_args()
    if not __debug__ or sys.flags.optimize:
        raise RuntimeError('all exact-arithmetic assertions must be enabled')
    data = args.data.resolve(strict=True)
    needed = ('RelationInput.txt', 'v2minor.ids', 'inact64.ops',
              'dixon-extra3-windows.cert', 'dixon-extra4-full.cert')
    for name in needed:
        assert (data / name).is_file(), name
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    lake = shutil.which('lake') or 'lake'
    index = HERE.parents[1] / 'K28GlobalIndex'
    print(f"UNIT_PLANE_REPLAY_START={datetime.now(timezone.utc).isoformat()}", flush=True)
    matrix = output / 'actual.sparse'
    decoded = output / 'decoded.sparse'
    commands = (
        ('01-export', [lake, 'env', 'lean', '-j1', '--run', index / 'ExportSigned.lean', matrix]),
        ('02-decode', [PYTHON, '-B', index / 'source_matrix.py', 'export',
                       HERE.parents[4], decoded]),
        ('03-compare', [PYTHON, '-B', index / 'source_matrix.py', 'compare', matrix, decoded]),
        ('04-candidate', [PYTHON, '-B', HERE / 'reduce_plane.py', data, output / 'plane.cert']),
        ('05-independent-check', [PYTHON, '-B', HERE / 'check_plane.py', data,
                                  output / 'plane.cert', matrix, output / 'weights.hex']),
        ('06-log-bounds', [PYTHON, '-B', HERE / 'log_bounds.py', data / 'RelationInput.txt',
                           output / 'weights.hex', output / 'dyadic.txt']),
    )
    for name, command in commands:
        invoke(command, output / (name + '.txt'))
    plane = (output / '05-independent-check.txt').read_text(encoding='utf-8')
    assert 'EXACT_INCLUSION_AND_PRIMITIVE_PLANE compressed_pairs=9956' in plane
    assert 'BOTH_PRIMITIVE_PLANE_ROWS_IN_SIGNED_LEFT_KERNEL rows=149155 columns=92638 nnz=2848019' in plane
    logs = (output / '06-log-bounds.txt').read_text(encoding='utf-8')
    assert 'regulator_of_subgroup strict_abs_bounds ' in logs
    assert 'RESIDUAL_INDEX_STRICT_DYADIC_RANGE exponents ' in logs
    assert 'SUBGROUP_LOG_BOUNDS_ONLY not classNumber or full regulator' in logs
    print(plane, end='')
    print('\n'.join(line for line in logs.splitlines()
                    if line.startswith(('EXACT_NORM_ROWS', 'log00', 'log01', 'log10', 'log11',
                                        'regulator_of_subgroup', 'RESIDUAL_INDEX', 'SUBGROUP'))))
    print('UNIT_PLANE_REPLAY_OK; NOT_CLASS_NUMBER_NOT_FULL_REGULATOR', flush=True)


if __name__ == '__main__':
    main()
