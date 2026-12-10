#!/usr/bin/env python3
"""Produce/replay a sparse matrix row subset (only a one-sided lattice bound).

Rows with greatest support are considered for deletion first. At discovery
 time each column keeps at least min(original degree, --min-degree) entries.
 The certificate is just an increasing list of retained zero-based row IDs.
"""

import argparse
from array import array
from pathlib import Path


def header(stream):
    m, n = map(int, stream.readline().split())
    if min(m, n) < 0:
        raise ValueError("negative matrix dimension")
    return m, n


def short_rows(path, want, min_degree):
    with path.open("rb") as source:
        m, n = header(source)
        if not 0 <= want <= m or min_degree < 0:
            raise ValueError("invalid subset size or minimum degree")
        width = []
        columns = array("I")
        start = [0]
        degree = [0] * n
        for line in source:
            fields = line.split()
            k = int(fields[0])
            if k < 0 or len(fields) != 2 * k + 1:
                raise ValueError("inconsistent sparse row length")
            width.append(k)
            last = -1
            for token in fields[1::2]:
                col = int(token)
                if not last < col < n:
                    raise ValueError("unsorted or invalid sparse column")
                last = col
                degree[col] += 1
                columns.append(col)
            start.append(len(columns))
        if len(width) != m:
            raise ValueError("inconsistent number of rows")

    keep = bytearray([1]) * m
    floor = [min(d, min_degree) for d in degree]
    need = m - want
    for i in sorted(range(m), key=width.__getitem__, reverse=True):
        if need == 0:
            break
        support = columns[start[i]:start[i + 1]]
        if all(degree[col] > floor[col] for col in support):
            for col in support:
                degree[col] -= 1
            keep[i] = 0
            need -= 1
    return m, n, [i for i, marked in enumerate(keep) if marked]


def read_ids(path):
    with path.open("rb") as cert:
        magic, *dims = cert.readline().split()
        m, n, k = map(int, dims)
        if magic != b"K28ROWS1" or min(m, n, k) < 0 or k > m:
            raise ValueError("invalid row selection header")
        selected = []
        previous = -1
        for line in cert:
            (i,) = map(int, line.split())
            if not previous < i < m:
                raise ValueError("unsorted or invalid selected row")
            selected.append(i)
            previous = i
        if len(selected) != k:
            raise ValueError("inconsistent row selection length")
    return m, n, selected


def write_subset(source_path, output_path, m, n, keep):
    with source_path.open("rb") as source, output_path.open("xb") as out:
        if header(source) != (m, n):
            raise ValueError("row certificate dimensions do not match matrix")
        out.write(f"{len(keep)} {n}\n".encode("ascii"))
        count, j = 0, 0
        for i, line in enumerate(source):
            count += 1
            if j < len(keep) and i == keep[j]:
                if not line.endswith(b"\n"):
                    line += b"\n"
                out.write(line)
                j += 1
        if count != m or j != len(keep):
            raise ValueError("inconsistent number of rows in matrix")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("selection", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--keep", type=int)
    mode.add_argument("--replay", action="store_true")
    parser.add_argument("--min-degree", type=int, default=4)
    args = parser.parse_args()
    if args.replay:
        m, n, keep = read_ids(args.selection)
    else:
        m, n, keep = short_rows(args.matrix, args.keep, args.min_degree)
    write_subset(args.matrix, args.out, m, n, keep)
    if not args.replay:
        with args.selection.open("x", encoding="ascii", newline="\n") as out:
            print("K28ROWS1", m, n, len(keep), file=out)
            for i in keep:
                print(i, file=out)
    print(f"selected_rows={len(keep)} original_rows={m} columns={n}")


if __name__ == "__main__":
    main()
