#!/usr/bin/env python3
"""Check determinant sign, sparse steps, and invalid proof rejection."""
import random
import subprocess
import sys
from pathlib import Path
import tempfile


def det3(a):
    b = [[x % 3 for x in row] for row in a]
    d = 1
    for j in range(len(b)):
        p = next((i for i in range(j, len(b)) if b[i][j]), None)
        if p is None:
            return 0
        if p != j:
            b[j], b[p] = b[p], b[j]
            d = -d
        pivot = b[j][j]
        d = d * pivot % 3
        for i in range(j + 1, len(b)):
            f = b[i][j] * pivot % 3
            b[i][j:] = [(x - f * y) % 3 for x, y in zip(b[i][j:], b[j][j:])]
    return d


def run(exe, root, matrix, rows, tape, expect_error=''):
    n = len(matrix[0]); m = len(matrix)
    with (root / 'input').open('w') as f:
        print(m, n, file=f)
        for row in matrix:
            entries = [(j, val) for j, val in enumerate(row) if val]
            print(len(entries), *[v for pair in entries for v in pair], file=f)
    with (root / 'ids').open('w') as f:
        print('K28ROWS1', m, n, n, file=f)
        print(*rows, sep='\n', file=f)
    with (root / 'tape').open('w') as f:
        print('K28INACTOPS1', n, n, file=f)
        print(tape, file=f)
    p = subprocess.run([exe, 'input', 'ids', 'tape'], cwd=root, capture_output=True, text=True)
    d = det3([matrix[i] for i in rows])
    if expect_error:
        assert p.returncode and expect_error in p.stderr, (expect_error, p)
    elif d:
        assert not p.returncode and p.stdout.strip().endswith(f' det_mod3={d}'), (d, p)
    else:
        assert p.returncode and 'singular mod 3' in p.stderr, p


def main(exe):
    rng = random.Random(20261210)
    with tempfile.TemporaryDirectory() as path:
        root = Path(path)
        a = [[2, -2], [-1, 2], [-2, -5], [0, 0]]
        run(exe, root, a, [0, 2], 's 0\n+ 0 1 -2\np 1 1')
        run(exe, root, a, [0, 2], 's 0\np 1 1', 'not isolated')
        run(exe, root, a, [0, 2], 's 0\n+ 0 1 -2\np 1 1\n+ 0 1 1', 'removed row')
        run(exe, root, a, [1, 2], 's 0\ns 1')
        run(exe, root, [[0, -2], [-1, 0]], [0, 1], 'p 1 0\np 0 1')
        run(exe, root, [[1, 1], [-2, -2]], [0, 1], 's 0\ns 1')
        for n in range(1, 21):
            for _ in range(3):
                r = list(range(n + 3)); rng.shuffle(r); r = sorted(r[:n])
                a = [[rng.randrange(-9, 10) for _ in range(n)] for _ in range(n + 3)]
                run(exe, root, a, r, '\n'.join(f's {j}' for j in reversed(range(n))))
        n = 515
        a = [[int(i == j) for j in range(n)] for i in range(n)]
        # Use both adjacent 512-bit words; ensure row reduction crosses the boundary.
        a[-3][1] = a[-2][1] = a[1][-2] = a[1][-1] = 1
        run(exe, root, a, list(range(n)), '\n'.join(f's {j}' for j in range(n)))
    print('tiny independent det_mod3 and level-boundary checks passed')


if __name__ == '__main__':
    main(str(Path(sys.argv[1]).resolve(strict=True)))
