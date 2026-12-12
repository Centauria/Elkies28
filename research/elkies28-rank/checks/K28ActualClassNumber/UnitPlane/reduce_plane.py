"""Produce balanced integral weights in the span of the two K28 unit relations."""
from argparse import ArgumentParser
from math import gcd, isqrt
from pathlib import Path
import sys


def balanced(d, t):
    """Gauss-reduce the lattice spanned by (0,d),(1,-t); avoid huge Gram updates."""
    x, y, u, v = 0, d, 1, -t
    limit = isqrt(d)
    while abs(v) > limit:
        q = y // v
        x, y, u, v = u, v, x - q * u, y - q * v
    while True:
        if u * u + v * v < x * x + y * y:
            x, y, u, v = u, v, x, y
        n = x * x + y * y
        q = (2 * (x * u + y * v) + n) // (2 * n)
        if q == 0:
            break
        u, v = u - q * x, v - q * y
    if x * v - y * u < 0:
        u, v = -u, -v
    assert x * v - y * u == d
    return x, y, u, v


def read(path, row):
    with path.open(encoding='ascii') as f:
        assert f.readline().split() == ['K28ROWORDER2', '149155', '92638', str(row), '9954']
        values = [int(line, 16) for line in f]
    assert len(values) == 9955 and values[0] > 0
    return values[0], values[1:]


def divide(a, b, d, transform):
    x, y, u, v = transform
    p, r = divmod(x * a + y * b, d)
    q, s = divmod(u * a + v * b, d)
    if r or s:
        raise ValueError('nonintegral coordinate of proposed saturation')
    return p, q


def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    for d, t in ((7, 3), (25, 11), (23, 22)):
        transform = balanced(d, t)
        x, y, u, v = transform
        for a, b in ((-d, 0), (0, -3*d), (t, 1), (2*t+d, 2)):
            p, q = divide(a, b, d, transform)
            assert (v*p-y*q, -u*p+x*q) == (a, b)
        try:
            divide(1, 0, d, transform)
        except ValueError:
            pass
        else:
            raise AssertionError('accepted a nonintegral quotient')
    print('SMALL_BALANCED_TEST_PASS', flush=True)
    d, a = read(args.data / 'dixon-extra3-windows.cert', 3)
    e, b = read(args.data / 'dixon-extra4-full.cert', 4)
    assert e == 3*d and d.bit_length() == 35578 and gcd(d, 30030) == 1
    t = (a[0] * pow(b[0], -1, d)) % d
    assert gcd(t, d) == 1
    transform = balanced(d, t)
    x, y, u, v = transform
    # Store E, not M.  The verifier only needs the two exact identities W = E Y.
    print('DENOMINATOR_BITS', d.bit_length(), e.bit_length(), 'SLOPE_BITS', t.bit_length(),
          'GAUSS_MATRIX_BITS', *(i.bit_length() for i in transform), flush=True)
    with args.output.open('x', encoding='ascii', newline='\n') as f:
        print('K28UNITPLANE1 149155 92638 3 4 9954', file=f)
        print(*(format(i, 'x') for i in (v, -y, -u, x)), file=f)
        for i, j in [(-d, 0), (0, -e), *zip(a, b, strict=True)]:
            p, q = divide(i, j, d, transform)
            print(format(p, 'x'), format(q, 'x'), file=f)
    print('CANDIDATE_WRITTEN', args.output, flush=True)


if __name__ == '__main__':
    main()
