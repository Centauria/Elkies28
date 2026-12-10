#!/usr/bin/env python3
"""Convert historical raw signed CSR to candidate retained sparse text.

This does not authenticate the candidate as FullData.A. Compare the complete
output with an independent signed export from the current Lean payload.
"""

import argparse
import hashlib
from pathlib import Path


ROWS = 149155
RAW_COLS = 92945
RETAINED = 92638
OLD_SHA256 = "c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1"


def read_rows(source):
    digest = hashlib.sha256()
    with source.open("rb") as file:
        line = file.readline()
        digest.update(line)
        if line.split() != [b"#", b"rows", b"149155", b"columns", b"92945"]:
            raise ValueError("unexpected historical CSR header")
        count = 0
        for raw_line in file:
            digest.update(raw_line)
            entries = [tuple(map(int, field.split(b":"))) for field in raw_line.split()]
            last = -1
            for col, val in entries:
                if not last < col < RAW_COLS or not val:
                    raise ValueError(f"invalid entry in historical CSR row {count}")
                last = col
            count += 1
            yield entries
        if count != ROWS or digest.hexdigest() != OLD_SHA256:
            raise ValueError("historical CSR row count or SHA-256 mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("historical_integer_csr", type=Path)
    parser.add_argument("out_sparse", type=Path)
    parser.add_argument("--keep", type=Path, help="optional raw column IDs, one per line")
    args = parser.parse_args()

    seen = set()
    entries = 0
    for row in read_rows(args.historical_integer_csr):
        seen.update(col for col, _ in row)
        entries += len(row)
    keep = sorted(seen)
    if len(keep) != RETAINED:
        raise ValueError(f"unexpected retained column count {len(keep)}")
    inverse = {col: j for j, col in enumerate(keep)}
    with args.out_sparse.open("x", encoding="ascii", newline="\n") as out:
        print(ROWS, RETAINED, file=out)
        for row in read_rows(args.historical_integer_csr):
            fields = [str(len(row))]
            for col, val in row:
                fields.extend((str(inverse[col]), str(val)))
            print(" ".join(fields), file=out)
    if args.keep:
        with args.keep.open("x", encoding="ascii", newline="\n") as out:
            for col in keep:
                print(col, file=out)
    print(f"historical candidate rows={ROWS} columns={RETAINED} nnz={entries}")


if __name__ == "__main__":
    main()
