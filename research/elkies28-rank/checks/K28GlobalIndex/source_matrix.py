#!/usr/bin/env python3
"""Export from the current Lean source literals, and check sparse files row by row.

The independent Lean exporter is the semantic reference. This decoder is also
usable before the Lean dependencies have been built; it never takes a historical
CSR or its hash as the definition of the matrix.
"""

from argparse import ArgumentParser
from itertools import zip_longest
from pathlib import Path
import re

ROWS, RAW, COLS = 149155, 92945, 92638
COL_BASE, EXP_BASE = 131072, 32


def table(path, page, count, per_page, width):
    text = path.read_text(encoding="utf-8")
    begin = f"private def {page} (p : Nat) : Nat :=\n"
    body = text.split(begin, 1)[1].split("\n\n", 1)[0]
    lines = iter(body.splitlines())
    npage = (count + per_page - 1) // per_page
    mask = (1 << width) - 1
    result = []

    def tree(lo, hi):
        s = next(lines).strip()
        m = re.fullmatch(r"if p < ([0-9]+) then", s)
        if m:
            mid = int(m[1])
            if not lo < mid < hi:
                raise ValueError(f"invalid split {mid} in [{lo},{hi}) in {path}")
            tree(lo, mid)
            if next(lines).strip() != "else":
                raise ValueError(f"missing else in {path}")
            tree(mid, hi)
        elif hi == lo + 1 and re.fullmatch(r"0x[0-9a-fA-F]+", s):
            value = int(s, 16)
            if value >> (width * per_page):
                raise ValueError(f"nonzero bits outside {page} page {lo}")
            for _ in range(min(per_page, count - lo * per_page)):
                result.append(value & mask)
                value >>= width  # Last-page padding is outside the wrapper's domain.
        else:
            raise ValueError(f"invalid {page} leaf for [{lo},{hi})")

    tree(0, npage)
    if next(lines, None) is not None or len(result) != count:
        raise ValueError(f"wrong number of {page} slots")
    return result


def row(code, inv, raw=RAW, col_base=COL_BASE, exp_base=EXP_BASE):
    count, code = code % col_base, code // col_base
    last = -1
    entries = []
    for _ in range(count):
        code, word = divmod(code, col_base * exp_base)
        fld, col = divmod(word, col_base)
        if not last < col < raw or fld < 2 or col not in inv:
            raise ValueError(f"invalid/nonretained packed entry {col}:{fld}")
        last = col
        sign = -1 if fld & 1 else 1
        entries.append((inv[col], sign * (fld // 2)))
    if code:
        raise ValueError("trailing data in packed row")
    return entries


def verify_keep(keep, raw):
    if not keep or keep[0] < 0 or keep[-1] >= raw or any(
        a >= b for a, b in zip(keep, keep[1:])
    ):
        raise ValueError("keep is not a strictly increasing bounded enumeration")


def export(root, dest):
    full = root / "proof" / "FullData"
    keep = table(full / "Projection.lean", "keepCodePage", COLS, 64, 17)
    verify_keep(keep, RAW)
    inv = {c: i for i, c in enumerate(keep)}
    lean_inv = table(full / "Projection.lean", "invCodePage", RAW, 64, 17)
    if any(lean_inv[c] != i for c, i in inv.items()):
        raise ValueError("literal inverse table disagrees on a retained index")
    data = table(full / "Payload.lean", "rowCodePage", ROWS, 16, 586)
    with dest.open("x", encoding="ascii", newline="\n") as f:
        f.write(f"{ROWS} {COLS}\n")
        for i, code in enumerate(data):
            try:
                entries = row(code, inv)
            except ValueError as e:
                raise ValueError(f"row {i}: {e}") from e
            f.write(str(len(entries)) + "".join(f" {j} {v}" for j, v in entries) + "\n")


def sparse(path):
    with path.open(encoding="ascii") as f:
        dims = f.readline().split()
        if len(dims) != 2:
            raise ValueError(f"{path}: expected `rows cols`")
        m, n = map(int, dims)
        if m < 0 or n < 0:
            raise ValueError(f"{path}: negative dimensions")
        yield m, n
        for r in range(m):
            a = list(map(int, f.readline().split()))
            if not a or a[0] < 0 or len(a) != 2 * a[0] + 1:
                raise ValueError(f"{path}: wrong entry count in row {r}")
            prev = -1
            entries = []
            for j, x in zip(a[1::2], a[2::2]):
                if not prev < j < n or x == 0:
                    raise ValueError(f"{path}: noncanonical entry {j}:{x} in row {r}")
                prev = j
                entries.append((j, x))
            yield entries
        if f.read(1):
            raise ValueError(f"{path}: trailing data")


def compare(a, b):
    m, nnz = 0, 0
    for i, (x, y) in enumerate(zip_longest(sparse(a), sparse(b))):
        if x != y:
            raise ValueError(f"matrix mismatch at {'header' if i == 0 else f'row {i - 1}'}: {x} != {y}")
        if i == 0:
            m, n = x
        else:
            nnz += len(x)
    print(f"SIGNED_SPARSE_MATCH rows={m} cols={n} nnz={nnz}")


def self_test():
    from tempfile import TemporaryDirectory

    with TemporaryDirectory() as tmp:
        a, b = (Path(tmp) / name for name in ("a", "b"))
        a.write_text("private def foo (p : Nat) : Nat :=\n"
                     "  if p < 1 then\n    0x81\n  else\n    0x2\n\n")
        if table(a, "foo", 3, 2, 4) != [1, 8, 2]:
            raise RuntimeError("packed table test failed")
        # Raw column 1 is dropped. Positive even and negative odd entries
        # survive, and original col 3 becomes retained col 2.
        # count=2, (col=0,fld=4), (col=3,fld=7), word base=8*8.
        code = 2 + 8 * ((0 + 8 * 4) + 64 * (3 + 8 * 7))
        if row(code, {0: 0, 2: 1, 3: 2}, 4, 8, 8) != [(0, 2), (2, -3)]:
            raise RuntimeError("signed projection test failed")
        a.write_text("2 3\n2 0 2 2 -3\n0\n")
        b.write_text("2 3\n2 0 2 2 -3\n0\n")
        compare(a, b)
        for bad in ("2 3\n2 0 2 2 3\n0\n", "2 3\n2 2 -3 0 2\n0\n", "2 3\n0\n"):
            b.write_text(bad)
            try:
                compare(a, b)
            except ValueError:
                continue
            raise RuntimeError("accepted incorrect sparse file")


def main():
    p = ArgumentParser(description=__doc__)
    cmd = p.add_subparsers(dest="cmd", required=True)
    ex = cmd.add_parser("export")
    ex.add_argument("root", type=Path)
    ex.add_argument("dest", type=Path)
    co = cmd.add_parser("compare")
    co.add_argument("a", type=Path)
    co.add_argument("b", type=Path)
    cmd.add_parser("self-test")
    args = p.parse_args()
    if args.cmd == "export":
        export(args.root, args.dest)
    elif args.cmd == "compare":
        compare(args.a, args.b)
    else:
        self_test()


if __name__ == "__main__":
    main()
