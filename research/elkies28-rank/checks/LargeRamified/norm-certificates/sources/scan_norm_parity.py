"""Reconstruct, then independently check arithmetic for a candidate parity certificate.

This is a generator/diagnostic, not a Lean proof. The export supplies candidates;
all row products and root congruences are checked against the literal Lean data.
"""
from collections import Counter, defaultdict
from pathlib import Path
import math
import re

HERE = Path(__file__).resolve().parent
LARGE = HERE.parent.parent
FULL = LARGE.parent / 'FullMatrix' / 'data'
C1 = 64023127168000
K = 3436517841995946837496929249
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 48463)
BIG = (20650099,
       376018840263193489397987439236873583997122096511452343225772113000611087671413,
       315574902691581877528345013999136728634663121)
BAD_OUTSIDE = math.prod(BIG)
SMALL_BASIS = math.prod(SMALL)


def load():
    witness = LARGE / 'src' / 'K28KummerWitnessData.lean'
    data = {'110': [], '101': []}
    by_index = {}
    which = None
    for line in witness.open(encoding='utf-8'):
        header = re.match(r'def chi(110|101)_chunk_\d+ :', line)
        if header:
            which = header[1]
        row = re.fullmatch(r'\s*\((-?\d+), (\d+)\),? -- row (\d+)\s*', line)
        if row:
            a, n, idx = map(int, row.groups())
            assert by_index.setdefault(idx, (a, n)) == (a, n)
            data[which].append(idx)
    assert tuple(map(len, data.values())) == (40292, 40202)
    by_row = defaultdict(dict)
    for line in (FULL / 'Valuations.tsv').open(encoding='ascii'):
        i, p, k, e = map(int, line.split())
        if i not in by_index or p in SMALL:
            continue
        assert p not in BIG and e > 0, (i, p, k, e)
        assert by_row[i].setdefault(p, (k, e)) == (k, e), (i, p, k, e)
    return data, by_index, by_row


def certs(rows, by_index, by_row):
    for i in rows:
        a, n = by_index[i]
        b = n + 1
        s = a * C1 - b * K
        norm = abs(s ** 3 + A * s * b ** 2 + C * b ** 3)
        assert norm and math.gcd(norm, BAD_OUTSIDE) == 1, (i, norm)
        outside = norm
        for p in SMALL:
            while outside % p == 0:
                outside //= p
        factor_product = 1
        factors = []
        for p, (_k, e) in sorted(by_row[i].items()):
            r = (s * pow(b, -1, p)) % p
            assert (s - b * r) % p == 0
            assert (r ** 3 + A * r + C) % p == 0
            factors.append((p, r, e))
            factor_product *= p ** e
        assert factor_product == outside, (i, factor_product, outside)
        yield i, a, n, norm // outside, factors


def main():
    data, by_index, by_row = load()
    for name, indices in data.items():
        hist = Counter()
        ncols = 0
        for i, a, n, small, factors in certs(indices, by_index, by_row):
            assert pow(SMALL_BASIS, 128) % small == 0
            ncols += len(factors)
            for p, r, e in factors:
                hist[p, r] += e
        print(f'{name}: {len(indices)} rows, {ncols} row entries, {len(hist)} keys; '
              f'{sum(e & 1 for e in hist.values())} odd keys', flush=True)
        assert all(e % 2 == 0 for e in hist.values())


if __name__ == '__main__':
    main()
