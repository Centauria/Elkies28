"""Reconstruct two primitive integer relations and serialize their exact weights.

Only Python's integer arithmetic is used. The matrix must have been exported
from the current FullData.A by replay.py; the raw CSR is authenticated against
it on every retained column. The output is outside version control.
"""
from __future__ import annotations

import argparse
from math import gcd
from pathlib import Path
import sys

sys.set_int_max_str_digits(100000)
ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT / "research/elkies28-rank/checks/K28GlobalIndex"))
from source_matrix import table  # noqa: E402


def unroll(initial, operations):
    """Reverse the exact signed row-addition tape (not a modular solve)."""
    w = list(initial)
    for dst, src, a in reversed(operations):
        if w[dst]:
            w[src] -= w[dst] * a
    return w


def self_test():
    operations = [(2, 0, -13), (3, 2, -2)]
    w = unroll([0, 4, 11, -5], operations)
    assert w == [13, 4, 1, -5]
    rows = [{0: 1}, {1: 1}, {0: 2, 1: 1}, {0: 3, 1: 1}]
    assert all(coef * value == 0 for coef, value in zip(w, [0, 0, 0, 0]))
    assert [sum(w[i] * row.get(c, 0) for i, row in enumerate(rows)) for c in range(2)] == [0, 0]
    print("SIGNED_WEIGHT_DIRECTION_SELF_TEST_OK", flush=True)


def reconstruct(data: Path, certificate: Path, target: int):
    ids = (data / "v2minor.ids").read_text(encoding="ascii").split()
    assert tuple(map(int, ids[1:4])) == (149155, 92638, 92638)
    selected = list(map(int, ids[4:]))
    chosen = set(selected)
    assert len(chosen) == 92638 and selected == sorted(chosen)
    assert target not in chosen

    additions = []
    pivoted = set()
    columns = set()
    seeds = 0
    for line in (data / "inact64.ops").read_text(encoding="ascii").splitlines()[1:]:
        op, *values = line.split()
        if op == "+":
            dst, src, a = map(int, values)
            assert src in chosen and dst not in pivoted and src not in pivoted
            additions.append((dst, src, a))
        elif op == "p":
            row, col = map(int, values)
            assert row in chosen and row not in pivoted and col not in columns
            pivoted.add(row)
            columns.add(col)
        else:
            assert op == "s"
            col = int(values[0])
            assert col not in columns
            columns.add(col)
            seeds += 1
    assert len(columns) == 92638 and len(pivoted) == 92638 - seeds
    residual = [row for row in selected if row not in pivoted]
    assert len(residual) == seeds

    lines = certificate.read_text(encoding="ascii").splitlines()
    magic, rows, columns, row, remaining = lines[0].split()
    assert magic == "K28ROWORDER2"
    assert (int(rows), int(columns), int(row), int(remaining)) == (149155, 92638, target, seeds)
    assert len(lines) == seeds + 2
    initial = [0] * 149155
    initial[target] = -int(lines[1], 16)
    for row, value in zip(residual, lines[2:]):
        initial[row] = int(value, 16)
    w = unroll(initial, additions)
    common_divisor = 0
    for value in w:
        common_divisor = gcd(common_divisor, abs(value))
    assert common_divisor == 1 and w[target] < 0
    support = [(i, value) for i, value in enumerate(w) if value]
    assert w[target] in [value for _, value in support]
    print(f"PRIMITIVE_RELATION row={target} support={len(support)} "
          f"target_weight={w[target]} gcd=1", flush=True)
    return w


def read_raw_and_authenticate(data: Path, matrix: Path):
    keep = table(ROOT / "proof/FullData/Projection.lean", "keepCodePage", 92638, 64, 17)
    kept_set = set(keep)
    assert len(keep) == len(kept_set) == 92638 and keep == sorted(keep)
    raw_rows = []
    used = set()
    nnz = 0
    with (data / "RelationInteger.csr").open(encoding="ascii") as raw, matrix.open(encoding="ascii") as packed:
        assert raw.readline().strip() == "# rows 149155 columns 92945"
        assert packed.readline().strip() == "149155 92638"
        for i in range(149155):
            row = {}
            for token in raw.readline().split():
                col, value = map(int, token.split(":", 1))
                assert col not in row and 0 <= col < 92945 and value != 0 and col in kept_set
                row[col] = value
                used.add(col)
            raw_rows.append(row)
            tokens = packed.readline().split()
            assert len(tokens) == 1 + 2 * int(tokens[0])
            assert int(tokens[0]) == len(tokens) // 2
            coefficients = []
            for j in range(1, len(tokens), 2):
                col, value = map(int, tokens[j:j+2])
                assert 0 <= col < 92638 and value != 0
                coefficients.append((keep[col], value))
            assert sorted(set(col for col, _ in coefficients)) == sorted(row)
            assert dict(coefficients) == row and len(coefficients) == len(row)
            nnz += len(row)
        assert raw.readline() == "", "raw CSR has records after row 149155"
        assert packed.readline() == "", "matrix export has records after row 149155"
    assert used == kept_set
    assert sorted(set(range(92945)) - kept_set) and len(set(range(92945)) - kept_set) == 307
    assert nnz == 2848019
    print("CURRENT_SIGNED_MATRIX_AND_RAW_CSR_AUTHENTICATED rows=149155 retained_columns=92638 "
          "raw_columns=92945 globally_empty_raw_columns=307 nnz=2848019", flush=True)
    return raw_rows


def verify_integer_relations(weights, rows):
    for target, w in zip((3, 4), weights):
        sums = [0] * 92945
        for i, weight in enumerate(w):
            if weight:
                for col, value in rows[i].items():
                    sums[col] += weight * value
        assert not any(sums)
        print(f"EXACT_INTEGER_COLUMN_KERNEL_PASS row={target} all_columns=92945", flush=True)


def write_weights(weights, out: Path):
    valuation = out / "valuation-auth"
    valuation.mkdir(parents=True, exist_ok=False)
    counts = [sum(value != 0 for value in w) for w in weights]
    assert counts == [78261, 78262]
    support = sorted(set(i for w in weights for i, value in enumerate(w) if value))
    assert len(support) == 78263
    (out / "support.gp").write_text("[" + ",".join(map(str, support)) + "]\n", encoding="ascii")
    for k, w in zip((3, 4), weights):
        partitions = [[] for _ in range(8)]
        for i, value in enumerate(w):
            if value:
                partitions[len(partitions[0])].append((i, value))
        for number, partition in enumerate(partitions, 1):
            with (valuation / f"v{k}-{number:02d}.gp").open("xb") as stream:
                for i, value in partition:
                    stream.write(f"assignweight({k},{i},{value});\n".encode("ascii"))
    with (out / "pilot-support.txt").open("xb") as stream:
        for k, w in enumerate(weights):
            for i, value in enumerate(w):
                if value:
                    stream.write(f"{k} {i} {value}\n".encode("ascii"))
    print("CANONICAL_WEIGHTS_WRITTEN format='candidate_zero_based row signed_integer' counts=[78261,78262]", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("matrix", type=Path, help="fresh ExportSigned.lean output")
    parser.add_argument("output", type=Path, help="new private output directory")
    parser.add_argument("--row3-certificate", type=Path, required=True)
    args = parser.parse_args()
    self_test()
    data = args.data.resolve()
    args.output.mkdir(parents=True, exist_ok=False)
    args.matrix.resolve(strict=True)
    weights = [reconstruct(data, args.row3_certificate.resolve(strict=True), 3),
               reconstruct(data, (data / "dixon-extra4-full.cert").resolve(strict=True), 4)]
    rows = read_raw_and_authenticate(data, args.matrix)
    verify_integer_relations(weights, rows)
    write_weights(weights, args.output)
    print("INTEGER_WEIGHT_RECONSTRUCTION_COMPLETE no_BNF=True no_unit_or_class_number_claim=True", flush=True)


if __name__ == "__main__":
    main()
