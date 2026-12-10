#!/usr/bin/env python3
"""Check W A = 2 E (mod 4) with ordinary exact integer column sums.

No M4RI, right-kernel data, frame, solver intermediates, or producer bit-plane
arithmetic is needed. The free indices are explicit, in their original order.
"""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

from source_matrix import sparse


def read_certificate(path, dims, free):
    m, n = dims
    t = len(free)
    if not 0 < t < 32 or len(set(free)) != t or any(not 0 <= c < n for c in free):
        raise ValueError("bad expected free columns")
    with path.open(encoding="ascii") as f:
        if f.readline().split() != ["K28MOD4", "1", str(m), str(n), str(t)]:
            raise ValueError("bad certificate header")
        if list(map(int, f.readline().split())) != free:
            raise ValueError("wrong free columns")
        for _ in range(m):
            a = list(map(int, f.readline().split()))
            if len(a) != 2 or any(not 0 <= x < 2**t for x in a):
                raise ValueError("bad certificate row")
            yield a
        if f.read(1):
            raise ValueError("trailing certificate data")


def verify(matrix, certificate, free):
    rows = sparse(matrix)
    m, n = next(rows)
    t = len(free)
    sums = [[0] * n for _ in range(t)]
    used = nnz = 0
    for entries, (low, high) in zip(rows, read_certificate(certificate, (m, n), free), strict=True):
        if low or high:
            used += 1
            nnz += len(entries)
        for k, acc in enumerate(sums):
            w = ((low >> k) & 1) + 2 * ((high >> k) & 1)
            if w:
                for j, a in entries:
                    acc[j] += w * a
    for k, acc in enumerate(sums):
        for j, a in enumerate(acc):
            if a % 4 != (2 if j == free[k] else 0):
                raise ValueError(f"wrong residue at lane {k}, column {j}: {a % 4}")
    print(f"MOD4_LEFT_IDENTITY rows={m} cols={n} lanes={t} used_rows={used} used_nnz={nnz}")


def self_test():
    with TemporaryDirectory() as tmp:
        a, w = (Path(tmp) / name for name in ("matrix", "cert"))
        # 3 times the first row plus the second row is (-4, -6).
        a.write_text("2 2\n2 0 -1 1 -2\n1 0 -1\n", encoding="ascii")
        w.write_text("K28MOD4 1 2 2 1\n1\n1 1\n1 0\n", encoding="ascii")
        verify(a, w, [1])
        for bad in ("K28MOD4 1 2 2 1\n1\n0 0\n1 0\n",
                    "K28MOD4 1 2 2 1\n0\n1 1\n1 0\n",
                    "K28MOD4 1 2 2 1\n1\n1 1\n1 0\ngarbage\n"):
            w.write_text(bad, encoding="ascii")
            try:
                verify(a, w, [1])
            except ValueError:
                continue
            raise RuntimeError("bad certificate accepted")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("matrix", type=Path, nargs="?")
    p.add_argument("certificate", type=Path, nargs="?")
    p.add_argument("--free", type=int, nargs="+")
    p.add_argument("--self-test", action="store_true")
    a = p.parse_args()
    if a.self_test:
        self_test()
    elif a.matrix is not None and a.certificate is not None and a.free:
        verify(a.matrix, a.certificate, a.free)
    else:
        p.error("need MATRIX CERTIFICATE --free C... or --self-test")


if __name__ == "__main__":
    main()
