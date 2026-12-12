"""Algebraic LEFT-kernel verifier.  CPython standard library, no BNF/GRH/LLL.

Each line of ``sparse`` is  k  column  signedEntry ... .
Each line of ``short`` is  originalRow  x_hex  y_hex, in the exact coordinate
list described in the argument --ids / --ops.
No vector from a sixteen-unit candidate family is read.
The conclusion still requires an independent nonzero selected-column minor;
the printed rank theorem alone (without its receipt) is not inferred here.
"""
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
from math import gcd
from pathlib import Path
import re
import sys
from time import perf_counter

M, N, F, EXTRA96 = 149155, 92638, 9954, 96


def parse_tape(ids_file, tape_file):
    with ids_file.open(encoding="ascii") as stream:
        words = stream.read().split()
        assert words[:4] == ["K28ROWS1", str(M), str(N), str(N)]
    ids = list(map(int, words[4:]))
    assert len(ids) == N and len(set(ids)) == N
    assert all(0 <= i < M for i in ids) and ids == sorted(ids)
    chosen = set(ids)
    additions, pivoted, columns = [], set(), set()
    with tape_file.open(encoding="ascii") as stream:
        assert stream.readline().split() == ["K28INACTOPS1", str(M), str(N)]
        for line in stream:
            op, *args = line.split()
            if op == "+":
                i, j, a = map(int, args)
                assert i != j and a and i not in pivoted
                assert j in chosen and j not in pivoted
                additions.append((i, j, a))
                continue
            if op == "p":
                i, c = map(int, args)
                assert i in chosen and i not in pivoted
                pivoted.add(i)
            else:
                assert op == "s"
                c, = map(int, args)
            assert c not in columns and 0 <= c < N
            columns.add(c)
    assert len(columns) == N
    left = chosen - pivoted
    extra = sorted(set(range(M)) - chosen)
    assert len(left) == F and len(extra) == M - N
    coordinates = sorted(left | set(extra[:EXTRA96]))
    assert len(coordinates) == F + EXTRA96
    return ids, coordinates, additions


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--matrix", type=Path, required=True)
    ap.add_argument("--pair", type=Path, required=True)
    ap.add_argument("--ids", type=Path, required=True)
    ap.add_argument("--ops", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True,
                    help="new expanded-pair filename; never overwrites")
    args = ap.parse_args()
    assert not sys.flags.optimize and sys.version_info[:2] == (3, 12)
    start = perf_counter()
    print("START_UTC", datetime.now(timezone.utc).isoformat(), flush=True)
    for p in (args.matrix, args.pair, args.ids, args.ops):
        print("INPUT", p.resolve(strict=True), "SHA256", sha256(p.read_bytes()).hexdigest(), flush=True)
    ids, coords, adds = parse_tape(args.ids, args.ops)
    print("COORDINATE_COUNTS rows", M, "columns", N, "residual", F,
          "extras_first", EXTRA96, "compact_length", len(coords),
          "reverse_additions", len(adds), flush=True)
    w = [(0, 0)] * M
    with args.pair.open(encoding="ascii") as stream:
        for expected, line in zip(coords, stream, strict=False):
            fields = line.split()
            assert len(fields) == 3
            i = int(fields[0])
            assert i == expected
            assert all(re.fullmatch(r"-?[0-9a-f]+", v) for v in fields[1:])
            w[i] = tuple(int(v, 16) for v in fields[1:])
        assert stream.readline() == ""
    # Mathematically: after solving by backward substitution in the elimination
    # tape, the two supplied vectors represent weights of ORIGINAL A rows.
    a = [x for x, y in w]
    b = [y for x, y in w]
    for dst, src, factor in reversed(adds):
        for z in (a, b):
            if z[dst]:
                z[src] -= factor * z[dst]
    assert len(a) == len(b) == M and all(isinstance(c, int) for v in (a, b) for c in v)
    print("EXPANDED_SUPPORT", sum(bool(v) for v in a), sum(bool(v) for v in b),
          "MAX_BITS", max(abs(v).bit_length() for v in a + b), flush=True)
    # Cumulative gcd gives a finite minor certificate.  No all-minors loop.
    g = 0
    # Include original row identifiers in the compact finite certificate.
    nonzero = [(i, a[i], b[i]) for i in coords if a[i] or b[i]]
    for i, (row_i, xi, yi) in enumerate(nonzero):
        for row_j, xj, yj in nonzero[i+1:]:
            d = xi*yj - xj*yi
            if d:
                g0 = g
                g = gcd(g, abs(d))
                if g != g0:
                    print("MINOR_GCD_STAGE", row_i, row_j,
                          "det", hex(d), "gcd", hex(g), flush=True)
                if g == 1:
                    break
        if g == 1:
            break
    assert g == 1, "nonzero minor missing or cumulative gcd > 1"
    print("TWO_VECTOR_PLANE_SATURATION exact_2x2_minor_gcd=1 smith_invariants=1,1", flush=True)
    # Direct sparse-matrix accumulation in original rows; empty as a list.
    sums_x, sums_y = [0]*N, [0]*N
    nnz = 0
    with args.matrix.open(encoding="ascii") as stream:
        assert stream.readline().split() == [str(M), str(N)]
        for i, line in enumerate(stream):
            vals = list(map(int, line.split()))
            assert vals and len(vals) == 1 + 2*vals[0]
            nnz += vals[0]
            last = -1
            x, y = a[i], b[i]
            for c, value in zip(vals[1::2], vals[2::2], strict=True):
                assert last < c < N and value
                last = c
                sums_x[c] += x*value
                sums_y[c] += y*value
        assert i == M-1 and not stream.readline()
    assert nnz == 2848019
    assert not any(sums_x) and not any(sums_y)
    print("SIGNED_KERNEL_PASS every_column=92638 nnz=2848019", flush=True)
    assert sum(1 for v in a if v) == sum(1 for v in b if v) == 78455
    with args.output.resolve().open("x", encoding="ascii", newline="\n") as stream:
        for i, (x, y) in enumerate(zip(a, b, strict=True)):
            if x or y:
                print(i, format(x, "x"), format(y, "x"), file=stream)
    print("END_SECONDS", perf_counter()-start, flush=True)


if __name__ == "__main__":
    main()
