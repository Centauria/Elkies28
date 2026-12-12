"""Verify the exact saturation of the two *weight* rows, then unroll them.

No slope, division or lattice-reduction code from the producer is used. This
component continues UnitSaturation: its verified original units are necessary
for interpreting this calculation in the unit lattice, not for the Z identities.
"""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path
import re
import sys


def numbers(stream, n):
    parts = stream.readline().split()
    if len(parts) != n or any(not re.fullmatch(r'-?[0-9a-f]+', part) for part in parts):
        raise ValueError('bad signed hexadecimal coordinates')
    return tuple(int(part, 16) for part in parts)


def check_pair(matrix, new, old):
    a, b, c, d = matrix
    x, y = new
    if (a*x+b*y, c*x+d*y) != old:
        raise ValueError('incorrect integral change of generators')


def compact(data, path):
    with (data / 'dixon-extra3-windows.cert').open(encoding='ascii') as left, \
            (data / 'dixon-extra4-full.cert').open(encoding='ascii') as right, \
            path.open(encoding='ascii') as cert:
        assert cert.readline().split() == 'K28UNITPLANE1 149155 92638 3 4 9954'.split()
        for i, f in enumerate((left, right), 3):
            assert f.readline().split() == f'K28ROWORDER2 149155 92638 {i} 9954'.split()
        d3, d4 = numbers(left, 1)[0], numbers(right, 1)[0]
        assert d3 > 0 and d4 == 3*d3 and d3.bit_length() == 35578
        assert gcd(d3, 30030) == 1
        matrix = numbers(cert, 4)
        a, b, c, d = matrix
        assert a*d - b*c == d3
        coords = []
        content = d4
        for i in range(9956):
            if i < 2:
                old = ((-d3, 0), (0, -d4))[i]
            else:
                old = numbers(left, 1)[0], numbers(right, 1)[0]
            new = numbers(cert, 2)
            check_pair(matrix, new, old)
            content = gcd(content, old[1])
            coords.append(new)
        assert not any(f.read().strip() for f in (cert, left, right))
    # Original minors with column 3 have gcd d3 * content. Since det(E) = d3,
    # those same minors of Y have gcd 1. This also rules out further division
    # by any prime in the *ambient weight lattice*.
    assert content == 1
    pivot = coords[0]
    common = 0
    for x, y in coords:
        common = gcd(common, pivot[0]*y - pivot[1]*x)
    assert common == 1
    print('EXACT_INCLUSION_AND_PRIMITIVE_PLANE compressed_pairs=9956',
          'det_E=d3 d3_bits=35578 d4=3*d3 gcd_pivot_minors=1', flush=True)
    return coords


def expand(data, coords):
    with (data / 'v2minor.ids').open(encoding='ascii') as ids:
        assert ids.readline().split() == 'K28ROWS1 149155 92638 92638'.split()
        rows = [int(line) for line in ids]
    chosen = set(rows)
    assert len(chosen) == 92638 and rows == sorted(chosen)
    assert 0 <= rows[0] and rows[-1] < 149155 and chosen.isdisjoint({3, 4})
    ops, removed, covered = [], set(), set()
    with (data / 'inact64.ops').open(encoding='ascii') as tape:
        assert tape.readline().split() == 'K28INACTOPS1 149155 92638'.split()
        for line in tape:
            op, *args = line.split()
            if op == '+':
                dst, src, k = map(int, args)
                assert 0 <= dst < 149155 and src in chosen and dst != src and k
                assert dst not in removed and src not in removed
                ops.append((dst, src, k))
                continue
            if op == 'p':
                i, j = map(int, args)
                assert i in chosen and i not in removed
                removed.add(i)
            else:
                assert op == 's'
                j, = map(int, args)
            assert 0 <= j < 92638 and j not in covered
            covered.add(j)
    assert len(covered) == 92638 and len(removed) == 92638-9954
    weights = [(0, 0)] * 149155
    for row, pair in zip([3, 4] + sorted(chosen-removed), coords, strict=True):
        weights[row] = pair
    for dst, src, k in reversed(ops):
        x, y = weights[dst]
        if x or y:
            u, v = weights[src]
            weights[src] = u-k*x, v-k*y
    assert weights[3:5] == coords[:2]
    assert all(i in chosen or i in (3, 4) or pair == (0, 0) for i, pair in enumerate(weights))
    print('UNIMODULAR_WEIGHT_UNROLL additions=', len(ops), 'support=',
          sum(z != (0, 0) for z in weights), 'maxbits=',
          *(max(w[i].bit_length() for w in weights) for i in (0, 1)), flush=True)
    return weights


def check_columns(matrix, weights):
    totals = [(0, 0)] * 92638
    nnz = 0
    with matrix.open(encoding='ascii') as stream:
        assert stream.readline().split() == ['149155', '92638']
        for x, y in weights:
            n, *entries = map(int, stream.readline().split())
            assert len(entries) == 2*n
            prev = -1
            for j, a in zip(entries[::2], entries[1::2], strict=True):
                assert prev < j < 92638 and a
                prev = j
                if x or y:
                    u, v = totals[j]
                    totals[j] = u+a*x, v+a*y
            nnz += n
        assert not stream.read().strip() and nnz == 2848019
    assert all(v == (0, 0) for v in totals)
    print('BOTH_PRIMITIVE_PLANE_ROWS_IN_SIGNED_LEFT_KERNEL rows=149155 columns=92638 nnz=2848019', flush=True)


def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    parser.add_argument('plane', type=Path)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    check_pair((2, 1, -1, 3), (-4, 1), (-7, 7))
    try:
        check_pair((2, 1, -1, 3), (-4, 2), (-7, 7))
    except ValueError:
        pass
    else:
        raise AssertionError('corrupt pair accepted')
    weights = expand(args.data, compact(args.data, args.plane))
    check_columns(args.matrix, weights)
    with args.output.open('x', encoding='ascii', newline='\n') as stream:
        for idx, (x, y) in enumerate(weights):
            if x or y:
                stream.write(f'{idx} {x:x} {y:x}\n')
    print('SIGNED_PLANE_CHECK_OK; not full unit saturation', flush=True)


if __name__ == '__main__':
    main()
