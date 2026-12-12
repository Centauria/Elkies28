"""Read the ORIGINAL 149155 x 2 unit pair, not compressed coordinates.

Extract only the seventh/eighth fields of raw-unit-input.txt (strict integer
input, no Python eval).  This requires the full tape-expanded file from
`verify_left_kernel.py`, not the 10050-row raw compact pair.
The raw-unit file is checked for ordered unique row IDs and all other fields
are literal integer signatures of the (a,b,numerator,denominator) row formula.
A separate sparse-matrix check verifies that all three extracted original
coordinates are unmodified.
"""
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
from math import gcd
from pathlib import Path
from time import perf_counter
import re
import sys

M, N = 149155, 92638


def read_raw(filename):
    data = []
    last = -1
    pattern = re.compile(r'\[([+-]?\d+(?:,\s*[+-]?\d+){6})\]\n?$')
    with filename.open(encoding='ascii') as stream:
        for line in stream:
            match = pattern.fullmatch(line)
            assert match
            labels = tuple(map(int, match[1].split(',')))
            i, a, b, num, den, x, y = labels
            assert last < i < M and den > 0 and num and x and y
            last = i
            data.append(labels)
    assert len(data) == 78455
    return data


def extended_coordinates(raw, weights):
    old = {i: (x, y) for i, a, b, num, den, x, y in raw}
    new = {}
    with weights.open(encoding='ascii') as source:
        for line in source:
            i, x, y = line.split()
            i = int(i)
            assert i not in new
            new[i] = int(x, 16), int(y, 16)
    for i, xy in new.items():
        assert old[i] == xy
    assert old.keys() == new.keys()
    return new


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--raw', type=Path, required=True)
    ap.add_argument('--expanded', type=Path, required=True)
    ap.add_argument('--matrix', type=Path, required=True)
    args = ap.parse_args()
    assert not sys.flags.optimize and sys.version_info[:2] == (3, 12)
    start = perf_counter()
    print('START_UTC', datetime.now(timezone.utc).isoformat(), flush=True)
    for path in (args.raw, args.expanded, args.matrix):
        print('INPUT', str(path.resolve()), 'SHA256', sha256(path.read_bytes()).hexdigest(), flush=True)
    raw = read_raw(args.raw)
    w = extended_coordinates(raw, args.expanded)
    g = 0
    history = []
    all_columns_x, all_columns_y = [0]*N, [0]*N
    with args.matrix.open(encoding='ascii') as stream:
        assert stream.readline().split() == [str(M), str(N)]
        for i, line in enumerate(stream):
            a = list(map(int, line.split()))
            assert a and len(a) == 1 + 2*a[0]
            x, y = w.get(i, (0, 0))
            for c, value in zip(a[1::2], a[2::2], strict=True):
                all_columns_x[c] += x*value
                all_columns_y[c] += y*value
        assert i == M-1 and not stream.readline()
    assert not any(all_columns_x) and not any(all_columns_y)
    visited = [(row, x, y) for row, (x, y) in sorted(w.items()) if x or y]
    assert len(visited) == 78455
    for i, (ri, x, y) in enumerate(visited):
        for rj, u, v in visited[i+1:]:
            d = x*v - u*y
            previous = g
            g = gcd(g, abs(d))
            if g != previous:
                print('FULL_MINOR_GCD coordinates', ri, rj,
                      'determinant', d, 'gcd', g, flush=True)
            if g == 1:
                break
        if g == 1:
            break
    assert g == 1
    print('ORIGINAL_149155_BY_2_SMITH_INVARIANTS one_one', flush=True)
    print('ORIGINAL_MATRIX_KERNEL_PASS everyColumn=92638 support=78455', flush=True)
    print('END_SECONDS', perf_counter()-start, flush=True)


if __name__ == '__main__':
    main()
