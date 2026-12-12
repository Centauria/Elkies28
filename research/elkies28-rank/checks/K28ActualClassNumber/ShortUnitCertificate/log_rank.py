"""Exact dyadic logs and rank of the already authenticated short unit pair.
No approximation, float determinant, saturation or class-number inference is
made.  The precision lives in log_bounds' own function global namespace.
"""
from argparse import ArgumentParser
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'UnitPlane'))
import log_bounds as lb
from unit_box_certificate import A, C, INDEX, K, isolate


def check(raw: Path, weights: Path, output: Path, bits: int):
    assert bits >= 160 and __debug__ and not sys.flags.optimize
    lb.BITS = bits
    lb.Q = 1 << bits
    assert lb.BITS == bits and lb.Q == 1 << bits
    assert lb.log_interval.__globals__['Q'] == 1 << bits
    assert lb.atanh2.__globals__['BITS'] == bits
    # Strengthen the existing module's tail bound for configurable precision.
    lb.TERMS = max(64, (bits + 3) // 2)
    assert 9 * lb.Q < 4 * 3 ** (2 * lb.TERMS + 1)
    ln2 = lb.atanh2(1, 3)
    scale, roots = isolate(bits + 128)
    acc = [[(0, 0), (0, 0)] for _ in range(2)]
    with raw.open(encoding='ascii') as stream, weights.open(encoding='ascii') as wp:
        it = iter(wp)
        index = -1
        coeff = (0, 0)
        count = 0
        for i in range(149155):
            a, b, num, den = map(int, stream.readline().strip()[1:-1].split(','))
            t = a * INDEX - b * K
            assert den > 0 and (t**3 + A*t*b*b + C*b**3) * den == num * INDEX**3
            if index < i:
                line = next(it)
                index, x, y = line.split()
                index = int(index)
                coeff = int(x, 16), int(y, 16)
                assert i <= index < 149155 and any(coeff)
            if index != i:
                continue
            count += 1
            for j, theta in enumerate(roots[:2]):
                log = lb.log_interval(abs(t * scale - b * theta), INDEX * scale, abs(b), ln2)
                for k, w in enumerate(coeff):
                    acc[k][j] = lb.plus(acc[k][j], lb.scale(w, log))
        assert count == 78455 and next(it, None) is None and not stream.read().strip()
    (a, b), (c, d) = acc
    det = lb.plus(lb.times(a, d), lb.scale(-1, lb.times(b, c)))
    with output.open('x', encoding='ascii', newline='\n') as out:
        for name, value in zip(('log00', 'log01', 'log10', 'log11'), (a, b, c, d)):
            lb.enclose(name, value, bits, out)
        lb.enclose('subgroup_regulator', det, 2 * bits, out)
    print('SHORT_UNIT_DYADIC_LOGS terms=', count * 2, 'bits=', bits, flush=True)
    print('TWO_UNITS_INDEPENDENT exact dyadic determinant excludes zero', flush=True)
    print('NOT full-unit saturation, true regulator or class number', flush=True)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('raw', type=Path)
    p.add_argument('weights', type=Path)
    p.add_argument('output', type=Path)
    p.add_argument('--bits', type=int, default=800)
    args = p.parse_args()
    check(args.raw.resolve(strict=True), args.weights.resolve(strict=True), args.output.resolve(), args.bits)


if __name__ == '__main__':
    main()
