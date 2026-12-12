"""Exact dyadic intervals for the two log coordinates and subgroup determinant."""
from argparse import ArgumentParser
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from unit_box_certificate import A, C, INDEX, K, isolate  # noqa: E402

BITS = 160
Q = 1 << BITS
TERMS = 64


def atanh2(x, y):
    """Enclose 2*atanh(x/y) in units of 1/Q, using 0 <= x/y <= 1/3."""
    assert 0 <= x * 3 <= y and y > 0
    lo, hi = (x*Q)//y, (x*Q+y-1)//y
    l2, h2 = (lo*lo) >> BITS, (hi*hi+Q-1) >> BITS
    low = high = 0
    for j in range(1, 2*TERMS, 2):
        low += (lo*2)//j
        high += (hi*2+j-1)//j
        lo = (lo*l2) >> BITS
        hi = (hi*h2+Q-1) >> BITS
    # Tail <= (9/4) * (1/3)^(2*TERMS+1) < 1/Q.
    return low, high+1


def scale(w, interval):
    l, h = interval
    return (w*l, w*h) if w >= 0 else (w*h, w*l)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def times(x, y):
    corners = [a*b for a in x for b in y]
    return min(corners), max(corners)


def log_interval(n, den, error, ln2):
    # The logarithm changes by at most error/(n-error) by the mean value theorem.
    assert n > error >= 0 and error*Q <= n-error
    e = n.bit_length() - den.bit_length()
    if e >= 0:
        den <<= e
    else:
        n <<= -e
    if n < den:
        e -= 1
        n *= 2
    assert den <= n < 2*den
    lo, hi = plus(scale(e, ln2), atanh2(n-den, n+den))
    return lo-1, hi+1


def magnitude(x):
    l, h = x
    assert l <= h and l*h > 0, 'insufficient precision to separate zero'
    return x if l > 0 else (-h, -l)


def enclose(name, interval, fraction, stream):
    lo, hi = magnitude(interval)
    shift = lo.bit_length()-81
    assert shift >= 0
    m, n = lo >> shift, (hi >> shift)+1
    print(name, 'strict_abs_bounds', m, n, 'times_2_to', shift-fraction,
          'interval_relative_bits_at_least', lo.bit_length()-(hi-lo).bit_length()-1, flush=True)
    print(name, format(interval[0], 'x'), format(interval[1], 'x'), fraction, file=stream)
    return lo, hi


def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('raw', type=Path)
    parser.add_argument('weights', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert 9*Q < 4*3**(2*TERMS+1)
    ln2 = atanh2(1, 3)
    assert ln2[0]*100 > 69*Q and ln2[1]*100 < 70*Q
    for exponent in (-71, -2, 0, 1, 31):
        check = log_interval(1 << (100+exponent), 1 << 100, 0, ln2)
        a, b = scale(exponent, ln2)
        assert check[0] <= a <= b <= check[1]
    S, roots = isolate(BITS+128)
    assert len(roots) == 3 and roots[0]+1 < roots[1] and roots[1]+1 < roots[2]
    accum = [[(0, 0), (0, 0)] for _ in range(2)]
    with args.raw.open(encoding='ascii') as r, args.weights.open(encoding='ascii') as w:
        pairs = iter(w)
        idx = -1
        count = 0
        for i in range(149155):
            line = r.readline().strip()
            assert re.fullmatch(r'\[-?\d+,-?\d+,-?\d+,\d+\]', line)
            a, b, num, den = map(int, line[1:-1].split(','))
            t = a*INDEX-b*K
            assert den > 0 and num != 0
            assert (t**3 + A*t*b*b + C*b**3)*den == num*INDEX**3
            if idx < i:
                next_line = next(pairs, None)
                if next_line is None:
                    idx = 149155
                else:
                    row, x, y = next_line.split()
                    idx = int(row)
                    weights = int(x, 16), int(y, 16)
                    assert i <= idx < 149155 and any(weights)
            if idx != i:
                continue
            count += 1
            for j, theta in enumerate(roots[:2]):
                log = log_interval(abs(t*S-b*theta), INDEX*S, abs(b), ln2)
                for k, coeff in enumerate(weights):
                    accum[k][j] = plus(accum[k][j], scale(coeff, log))
        assert not r.read().strip() and next(pairs, None) is None and count == 78263
    print('EXACT_NORM_ROWS=149155 LITERAL_LOG_TERMS=', count*2, 'BITS=', BITS)
    (a, b), (c, d) = accum
    det = plus(times(a, d), scale(-1, times(b, c)))
    with args.output.open('x', encoding='ascii', newline='\n') as f:
        for name, value in zip(('log00', 'log01', 'log10', 'log11'), (a, b, c, d)):
            enclose(name, value, BITS, f)
        low, high = enclose('regulator_of_subgroup', det, 2*BITS, f)
        # Use only the weakened, outward-rounded external hR < 165*10^69,
        # R > 1895502 and 2^20 | h. Do not infer that this is the true R.
        lower = (low << 20) // (Q*Q*165*10**69)
        upper = (high + Q*Q*1895502-1) // (Q*Q*1895502)
        print('RESIDUAL_INDEX_STRICT_DYADIC_RANGE exponents', lower.bit_length()-1, upper.bit_length())
    print('SUBGROUP_LOG_BOUNDS_ONLY not classNumber or full regulator')


if __name__ == '__main__':
    main()
