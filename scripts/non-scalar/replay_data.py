#!/usr/bin/env python3
"""Extract pinned *data*, replay the signed reduction, and record the pilot rows.

No historical software is run. RelationReduced.csr is binary support, NOT the
integer matrix. Use it as a byte-for-byte check on the retention and permutation.
The pilot JSON contains source claims, not verified ideal-factorization proofs.
"""

import argparse
from hashlib import sha256
from itertools import zip_longest
import json
from pathlib import Path
import subprocess

BASE = "3e046f2836bf459078f7ceb032f24d5a20fd1b50"
ANCESTOR = "e4b8f175e615498b17ec081dd4fb3aa0cc6accd5"
PREFIX = "research/elkies28-rank/checks/FullMatrix/data"
HASHES = {
    "Columns.txt": "e3579c2ac6db3a8a5259958df7ce59e01fb4b805182a79aa69175a52033e32eb",
    "RelationInput.txt": "a7b522a226bfed89bc7838319e67659ed98627b79948dae868b5e5c432072145",
    "RelationInteger.csr": "c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1",
    "RelationReduced.csr": "d41a44d0126b8b49b4cd8affad9481678c4ce9086adb52f266b424bd523c94f2",
    "Valuations.tsv": "e8985c548fdcecced986b04cdce093da10d1d21c0c6731d9be468491e2ce0239",
}
ROWS, FULL, KEPT, NON_SCALAR, PILOT = 149155, 92945, 92638, 133640, 20


def require(test, msg):
    if not test:
        raise ValueError(msg)


def digest(path):
    with path.open("rb") as src:
        h = sha256()
        for buf in iter(lambda: src.read(1024 * 1024), b""):
            h.update(buf)
        return h.hexdigest()


def extract(repo, inputs):
    subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", ANCESTOR, BASE], check=True)
    for name in HASHES:
        path = inputs / name
        if path.exists():
            continue   # checked against the pin below before use
        with path.open("xb") as out:
            subprocess.run(["git", "-C", str(repo), "show", f"{ANCESTOR}:{PREFIX}/{name}"],
                           stdout=out, check=True)


def read_columns(path):
    columns = []
    with path.open(encoding="ascii") as src:
        for col, line in enumerate(src):
            pos, p, kind = line.split()
            require(int(pos) == col, f"bad column index {pos} at {col}")
            prime, n = int(p), int(kind[1:])
            require(prime >= 2 and (kind[0] == "r" and 0 <= n < prime or
                                    kind[0] == "j" and 1 <= n <= 3), f"bad column {col}")
            columns.append((prime, kind))
    require(len(columns) == len(set(columns)) == FULL, "bad column count or duplicate")
    return columns


def signed_rows(path, width):
    with path.open(encoding="ascii") as src:
        require(next(src) == f"# rows {ROWS} columns {width}\n", "wrong signed header")
        count = 0
        for row, line in enumerate(src):
            pairs = [tuple(map(int, cell.split(":"))) for cell in line.split()]
            prev = -1
            for col, exp in pairs:
                require(prev < col < width and exp != 0, f"bad entry in row {row}: {(col, exp)}")
                prev = col
            yield pairs
            count += 1
        require(count == ROWS, f"wrong signed row count {count}")


def replay(inputs, output):
    for name, expected in HASHES.items():
        require(digest(inputs / name) == expected, f"wrong SHA-256: {name}")
    columns = read_columns(inputs / "Columns.txt")
    support, odd = set(), set()
    for row in signed_rows(inputs / "RelationInteger.csr", FULL):
        support.update(c for c, e in row)
        odd.update(c for c, e in row if e % 2)
    require(len(odd) == KEPT and odd == support,
            f"parity deletion would drop nonzero integer entries: {sorted(support - odd)[:8]}")
    keep = sorted(odd)
    inverse = {orig: pos for pos, orig in enumerate(keep)}
    pilot = []
    out_matrix = output / "relation-signed-reduced.csr"
    out_keep = output / "keep.tsv"
    out_pilot = output / "pilot-source.json"
    with out_keep.open("x", encoding="ascii", newline="\n") as dst:
        for pos, orig in enumerate(keep):
            p, key = columns[orig]
            print(pos, orig, p, key, sep="\t", file=dst)
    with (inputs / "RelationReduced.csr").open(encoding="ascii", newline="") as binary, \
            (inputs / "RelationInput.txt").open(encoding="ascii") as source, \
            out_matrix.open("x", encoding="ascii", newline="\n") as dst:
        header = f"# rows {ROWS} columns {KEPT}\n"
        require(next(binary) == header, "bad binary header")
        dst.write(header)
        full_rows = signed_rows(inputs / "RelationInteger.csr", FULL)
        for i, (row, bits, coeffs) in enumerate(zip_longest(full_rows, binary, source)):
            require(row is not None and bits is not None and coeffs is not None,
                    f"source length mismatch at row {i}")
            a, b, n, d = json.loads(coeffs)
            require(all(type(x) is int for x in (a, b, n, d)) and d > 0 and
                    (b > 0 if i < NON_SCALAR else b == 0), f"bad input at row {i}")
            reduced = [(inverse[j], e) for j, e in row]
            require(bits == " ".join(str(j) for j, e in reduced if e % 2) + "\n",
                    f"binary replay mismatch at row {i}")
            dst.write(" ".join(f"{j}:{e}" for j, e in reduced) + "\n")
            if i < PILOT:
                pilot.append({
                    "row": i, "raw": {"a": a, "b": b, "norm_numerator": n, "norm_denominator": d},
                    "factors_from_source": [
                        {"original": j, "retained": inverse[j], "rational_prime": columns[j][0],
                         "key": columns[j][1], "exponent": e} for j, e in row
                    ],
                })
    with out_pilot.open("x", encoding="ascii", newline="\n") as dst:
        json.dump({"baseline": BASE, "data_ancestor": ANCESTOR, "source_sha256": HASHES,
                   "signed_reduced_sha256": digest(out_matrix), "keep_sha256": digest(out_keep),
                   "interval": [0, PILOT], "rows": pilot}, dst, indent=2, sort_keys=True)
        dst.write("\n")
    for path in (out_matrix, out_keep, out_pilot):
        print(f"{digest(path)}  {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--extract", action="store_true", help="extract only the five pinned input blobs")
    args = parser.parse_args()
    if args.extract:
        args.inputs.mkdir(mode=0o700, parents=True, exist_ok=True)
        extract(args.repo, args.inputs)
    args.output.mkdir(mode=0o700, parents=True, exist_ok=False)
    replay(args.inputs, args.output)


if __name__ == "__main__":
    main()
