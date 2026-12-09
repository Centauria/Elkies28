#!/usr/bin/env python3
"""Independent check of 0-based source positions, signs, omissions and root labels.

This does not import the replayer. It never interprets a source claim of a
valuation as a proved prime factorization. The first 20 rows' ordinary, simple
root exponents are also independently checked by exact Hensel lifting.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
from itertools import islice
import json
from math import gcd
from pathlib import Path

NROWS, NCOLS, NKEEP, END = 149155, 92945, 92638, 20
C1, C2, C3, C4 = (64023127168000, 10309553525987840512490787747,
                 -3858878002265332645698861066081585182608,
                 -69043295714402138353376748510210837676894689434302674)
K = 3436517841995946837496929249
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498


def check(ok, why):
    if not ok:
        raise ValueError(why)


def rows_from(path, width):
    data = path.read_text(encoding="ascii").splitlines()
    check(len(data) == NROWS + 1 and data[0] == f"# rows {NROWS} columns {width}",
          f"bad matrix shape: {path}")
    for row, string in enumerate(data[1:]):
        columns = {}
        last = -1
        for cell in string.split():
            col, exp = map(int, cell.split(":"))
            check(last < col < width and exp, f"invalid coordinate at {row}: {cell}")
            columns[col] = exp
            last = col
        yield columns


def lift(root, p, precision):
    """Hensel lift an already checked simple root of h to modulus p**precision."""
    inv = pow((3 * root * root + A) % p, -1, p)
    modulus = p
    for _ in range(1, precision):
        error, rem = divmod(root**3 + A * root + C, modulus)
        check(rem == 0, "not a lifted root")
        root += (-error * inv % p) * modulus
        modulus *= p
    check((root**3 + A * root + C) % modulus == 0, "invalid final lift")
    return root


def valuation_groups(path):
    with path.open("rb") as src:
        prefix = list(islice(src, 171))
        check(prefix == list(islice(src, 171)) and
              {int(line.split(b"\t")[0]) for line in prefix} == set(range(8)),
              "unexpected duplicate segment layout")
        src.seek(0)
        row, entries = 0, {}
        for line in src:
            i, p, j, e = map(int, line.split(b"\t"))
            if i == row + 1:
                yield entries
                row, entries = i, {}
            check(i == row and 1 <= j <= 3 and (p, j) not in entries and e != 0,
                  f"invalid valuation at row {i}")
            entries[p, j] = e
            if row == 7 and src.tell() == sum(map(len, prefix)):
                src.seek(sum(map(len, prefix)) * 2)
        check(row == NROWS - 1, f"valuation stream ended at {row}")
        yield entries


def verify(inputs, reduced, pilot):
    cols = []
    for i, line in enumerate((inputs / "Columns.txt").read_text(encoding="ascii").splitlines()):
        s, p, tag = line.split()
        check(int(s) == i, f"column position {s} ≠ {i}")
        cols.append((int(p), tag))
    check(len(cols) == NCOLS, "bad original column size")
    pos = {key: j for j, key in enumerate(cols)}
    check(len(pos) == NCOLS, "duplicate column label")
    keep = []
    for new, line in enumerate((reduced / "keep.tsv").read_text(encoding="ascii").splitlines()):
        cnew, old, p, tag = line.split("\t")
        old = int(old)
        check(new == int(cnew) and 0 <= old < NCOLS and cols[old] == (int(p), tag),
              f"keep mapping mismatch at {new}")
        keep.append(old)
    check(len(keep) == NKEEP and keep == sorted(set(keep)), "bad keep order or count")
    kept = set(keep)
    ordinal = {old: new for new, old in enumerate(keep)}
    report = json.loads(pilot.read_bytes())
    check(report["interval"] == [0, END] and len(report["rows"]) == END, "pilot coverage mismatch")
    check(report["signed_reduced_sha256"] ==
          hashlib.sha256((reduced / "relation-signed-reduced.csr").read_bytes()).hexdigest(),
          "wrong signed-reduction hash")
    check(report["keep_sha256"] == hashlib.sha256((reduced / "keep.tsv").read_bytes()).hexdigest(),
          "wrong keep hash")
    for file, expected in report["source_sha256"].items():
        check(hashlib.sha256((inputs / file).read_bytes()).hexdigest() == expected, f"wrong input hash: {file}")
    raw = (inputs / "RelationInput.txt").read_text(encoding="ascii").splitlines()
    bit = (inputs / "RelationReduced.csr").read_text(encoding="ascii").splitlines()
    check(len(raw) == NROWS and len(bit) == NROWS + 1 and
          bit[0] == f"# rows {NROWS} columns {NKEEP}", "wrong raw/binary shape")
    witnessed = set()
    checked_ordinary = 0
    j2r = {}
    valuations = valuation_groups(inputs / "Valuations.tsv")
    for i, (left, right) in enumerate(zip(rows_from(inputs / "RelationInteger.csr", NCOLS),
                                           rows_from(reduced / "relation-signed-reduced.csr", NKEEP),
                                           strict=True)):
        witnessed.update(left)
        check(set(left) <= kept, f"deleted nonzero at {i}")
        check({keep[c]: e for c, e in right.items()} == left, f"signed coordinate mismatch at {i}")
        check([c for c, e in right.items() if e % 2] == list(map(int, bit[i + 1].split())),
              f"parity mismatch at {i}")
        v = next(valuations)
        a, b, n, d = json.loads(raw[i])
        if i < 133640:
            check(b > 0 and gcd(a, b) == 1, f"bad primitive non-scalar source row {i}")
            decoded = {}
            for (p, j), e in v.items():
                if (p, f"j{j}") in pos:
                    dest = pos[p, f"j{j}"]
                else:
                    check(p not in {2, 3, 5, 7, 11, 13, 17, 19, 48463} and b % p != 0,
                          f"missing special/ordinary root at {i}, {p}, {j}")
                    r = -a * pow(b, -1, p) % p
                    check(j2r.setdefault((p, j), r) == r, f"inconsistent ordinal at {p}, {j}")
                    dest = pos[p, f"r{r}"]
                check(dest not in decoded, f"duplicate mapped valuation at {i}, {dest}")
                decoded[dest] = e
            check(decoded == left, f"source valuation sign, exponent or coordinate mismatch at {i}")
        else:
            # The scalar tail is needed for the retention/order, but is not part of the proof target.
            check(b == 0, f"non-scalar row in scalar tail {i}")
            expected, actual = defaultdict(list), defaultdict(list)
            for (p, _), e in v.items():
                expected[p].append(e)
            for j, e in left.items():
                actual[cols[j][0]].append(e)
            check({p: sorted(es) for p, es in expected.items()} ==
                  {p: sorted(es) for p, es in actual.items()}, f"scalar-tail valuation multiset at {i}")
        if i >= END:
            continue
        pr = report["rows"][i]
        check(pr["row"] == i and pr["raw"] ==
              {"a": a, "b": b, "norm_numerator": n, "norm_denominator": d}, f"wrong raw row {i}")
        check(pr["factors_from_source"] == [
            {"original": j, "retained": ordinal[j], "rational_prime": cols[j][0],
             "key": cols[j][1], "exponent": e} for j, e in left.items()], f"wrong sparse pilot row {i}")
        norm = C1*a**3 - C2*a*a*b + C3*a*b*b - C4*b**3
        check(Fraction(norm, C1) == Fraction(n, d), f"wrong signed field norm at {i}")
        abs_norm_candidate = Fraction(1)
        for j, e in left.items():
            p, tag = cols[j]
            abs_norm_candidate *= Fraction(p)**e
            if tag[0] == "r":
                r = int(tag[1:])
                check(C1 % p != 0 and b % p != 0 and e > 0, f"nonunit/negative ordinary case at {i}, {j}")
                # Use the transformed monic model, not the raw root test used above.
                q = lift((-C1*r-K) % p, p, e+1)
                x = a*C1-b*K-b*q
                check(x % p**e == 0 and x % p**(e+1) != 0, f"wrong ordinary exponent at {i}, {j}")
                checked_ordinary += 1
        check(abs_norm_candidate == abs(Fraction(n, d)), f"wrong degree-one norm product at {i}")
    check(witnessed == kept and next(valuations, None) is None, "keep is not exactly the signed support")
    print(f"All {NROWS} row positions and {NKEEP} keep positions match; checked {checked_ordinary} simple-root exponents in [0,{END}).")
    print("Small/exceptional primes and completeness in the maximal order are NOT proved by this tool.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--replay", required=True, type=Path)
    parser.add_argument("--pilot", type=Path, help="pilot JSON to check (default: replay/pilot-source.json)")
    args = parser.parse_args()
    verify(args.inputs, args.replay, args.pilot or args.replay / "pilot-source.json")


if __name__ == "__main__":
    main()
