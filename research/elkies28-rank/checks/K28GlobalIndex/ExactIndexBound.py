#!/usr/bin/env python3
"""Exact Hadamard index bound, conditional on full rational column rank.

A full-rank row lattice has index dividing each nonzero maximal minor. For
any such minor, both its squared row-Hadamard product and squared column-
Hadamard product are bounded by the products computed here. Optionally use a
proved 2-adic lower bound on the index to bound its odd part. This computes an
inequality, NOT a determinant multiple, odd saturation, or a rank witness.
"""

import argparse
import hashlib
from math import isqrt, prod
from pathlib import Path


def scan(path, shifts=None):
    with path.open("rb") as source:
        header = source.readline()
        digest = hashlib.sha256(header)
        m, n = map(int, header.split())
        if min(m, n) < 0 or m < n or (shifts is not None and len(shifts) != n):
            raise ValueError("invalid dimensions for Hadamard bound")
        cols = [0] * n
        rows = []
        entries = 0
        for line in source:
            digest.update(line)
            fields = line.split()
            k = int(fields[0])
            if k < 0 or len(fields) != 2 * k + 1:
                raise ValueError("inconsistent sparse row length")
            last = -1
            norm = 0
            for p in range(1, len(fields), 2):
                j, x = int(fields[p]), int(fields[p + 1])
                if not last < j < n or x == 0:
                    raise ValueError("unsorted or invalid sparse entry")
                last = j
                sq = x * x
                cols[j] += sq
                norm += sq if shifts is None else sq << (2 * shifts[j])
            rows.append(norm)
            entries += k
        if len(rows) != m:
            raise ValueError("inconsistent row count")
        return m, n, rows, cols, entries, digest.hexdigest()


def top_product(rows, n):
    return prod(sorted(rows, reverse=True)[:n])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path)
    parser.add_argument("--v2-at-least", type=int, default=0)
    parser.add_argument("--scale", action="store_true", help="try integral power-of-two column scaling")
    parser.add_argument("--out-hex", type=Path, help="write the actual integral bounds in hexadecimal")
    args = parser.parse_args()
    if args.v2_at_least < 0:
        parser.error("negative 2-adic valuation")
    m, n, rows, cols, entries, digest = scan(args.matrix)
    if not all(cols) or sum(norm > 0 for norm in rows) < n:
        raise ValueError("full column rank is impossible (zero column or too few nonzero rows)")
    bounds = {
        "rows": isqrt(top_product(rows, n)),
        "columns": isqrt(prod(cols)),
    }
    if args.scale:
        # Equalize the size of column norms within a factor of 2. The scaled
        # minor has determinant 2**sum(shifts) times its original determinant.
        widths = [(value.bit_length() - 1) // 2 for value in cols]
        high = max(widths, default=0)
        shifts = [high - width for width in widths]
        _, _, scaled_rows, _, _, scaled_digest = scan(args.matrix, shifts)
        if scaled_digest != digest:
            raise ValueError("matrix changed while computing scaled bound")
        bounds["scaled_rows"] = isqrt(top_product(scaled_rows, n)) >> sum(shifts)
    name = min(bounds, key=bounds.get)
    index = bounds[name]
    odd_index = index >> args.v2_at_least
    print(f"conditional_on_full_rank rows={m} columns={n} nnz={entries} sha256={digest}")
    for key, value in bounds.items():
        print(f"{key}_index_bound_bits={value.bit_length()}")
    print(f"best={name} index_bound_bits={index.bit_length()} "
          f"odd_index_bound_bits={odd_index.bit_length()} v2_at_least={args.v2_at_least}")
    if args.out_hex:
        with args.out_hex.open("x", encoding="ascii", newline="\n") as out:
            out.write(f"index_bound {index:x}\nodd_index_bound {odd_index:x}\n")


if __name__ == "__main__":
    main()
