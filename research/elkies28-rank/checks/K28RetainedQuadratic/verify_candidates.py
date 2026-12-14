#!/usr/bin/env python3
"""Independent selected-prime verifier; no candidate-screen arithmetic is imported."""
from __future__ import annotations

from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "research/elkies28-rank/checks/K28GlobalIndex"))
from source_matrix import table  # noqa: E402


def definitions() -> tuple[int, int, int, int, int, int, int, int]:
    text = (ROOT / "proof/K28Cubic.lean").read_text(encoding="utf-8")
    eta = (ROOT / "proof/K28EtaGenerator.lean").read_text(encoding="utf-8")
    names = ("c1", "c2", "c3", "c4", "k", "cubA", "cubC", "xiD")
    values = []
    for name in names:
        source = eta if name == "xiD" else text
        found = re.findall(r"\bdef " + name + r" : ℤ :=\s*(-?\d+)", source)
        assert len(found) == 1, name
        values.append(int(found[0]))
    return tuple(values)


def staged_power(value: int, exponent: int, prime: int) -> int:
    result = 1
    base = value % prime
    assert exponent >= 0
    while exponent:
        if exponent & 1:
            result = result * base % prime
        base = base * base % prime
        exponent >>= 1
    return result


def short_vectors() -> list[tuple[int, int, int]]:
    text = (ROOT / "proof/K28ActualTwoTorsionShort.lean").read_text(encoding="utf-8")
    body = text.split("def shortZ : Fin 22 → T := ![", 1)[1].split("]\ndef shortU", 1)[0]
    rows = [tuple(map(int, row)) for row in re.findall(r"\((-?\d+),(-?\d+),(-?\d+)\)", body)]
    assert len(rows) == 22
    return rows


def raw_c000_lines() -> list[str]:
    text = (ROOT / "proof/raw/K28C000.lean").read_text(encoding="utf-8")
    body = text.split("def rawData : List Column := [", 1)[1].split(
        "]\ntheorem rawData_length : rawData.length = 200", 1)[0]
    entries = [line.strip().rstrip(",") for line in body.splitlines()
               if line.strip().startswith("Elkies28.")]
    assert len(entries) == 200
    return entries


def datum_fields(namespace: str, datum: str) -> tuple[int, int, int, int]:
    text = (ROOT / "proof/roots" / f"{namespace}.lean").read_text(encoding="utf-8")
    found = re.findall(r"def " + datum + r" : Datum :=\s*⟨\s*(\d+),\s*(\d+),\s*(\d+),\s*(-?\d+),", text)
    assert len(found) == 1, (namespace, datum)
    return tuple(map(int, found[0]))


def main() -> None:
    parser = ArgumentParser()
    parser.add_argument("--input", type=Path, default=HERE / "candidates.txt")
    args = parser.parse_args()
    assert __debug__, "run without optimization"
    lines = args.input.read_text(encoding="ascii").splitlines()
    assert lines[0] == "K28RETAINEDCHAR1 22" and len(lines) == 23
    candidates = []
    for line in lines[1:]:
        fields = [part.strip() for part in line.split("|")]
        assert len(fields) == 8
        raw, namespace, datum, p, raw_root, t, eta, mask = fields
        candidates.append((int(raw), namespace, datum, int(p), int(raw_root),
                           int(t), int(eta), int(mask)))
    assert len({row[0] for row in candidates}) == 22
    c1, c2, c3, c4, k, A, C, d = definitions()
    short = short_vectors()
    raw_lines = raw_c000_lines()
    keep = table(ROOT / "proof/FullData/Projection.lean", "keepCodePage", 92638, 64, 17)
    inverse = table(ROOT / "proof/FullData/Projection.lean", "invCodePage", 92945, 64, 17)
    retained = []
    matrix = []
    for raw, namespace, datum, p, raw_root, t, eta, old_mask in candidates:
        assert raw < len(raw_lines)
        expected = f"Elkies28.K28Column.ofDatum Elkies28.{namespace}.{datum}"
        assert raw_lines[raw] == expected, (raw, raw_lines[raw], expected)
        assert datum_fields(namespace, datum) == (raw, p, raw_root, t)
        assert p > 2 and all(p % divisor for divisor in range(2, isqrt(p)+1))
        assert p % 4 == 1 and c1 % p and 0 <= raw_root < p
        assert (c1*raw_root**3 + c2*raw_root**2 + c3*raw_root + c4) % p == 0
        assert (t**3 + A*t + C) % p == 0
        assert (t + c1*raw_root + k) % p == 0
        assert 0 <= eta < p and (c1*eta - (t*t-k*t-2*d)) % p == 0
        slot = keep.index(raw)
        assert inverse[raw] == slot
        retained.append(slot)
        row = []
        for a, b, c in short:
            value = (a+b*t+c*eta) % p
            assert value != 0, (raw, p, "zero residue")
            sign = staged_power(value, (p-1)//2, p)
            assert sign in (1, p-1)
            row.append(int(sign == p-1))
        assert sum(bit << i for i, bit in enumerate(row)) == old_mask
        matrix.append(row)
    # Full row reduction, independently of the screen's high-bit sparse basis.
    rank = 0
    pivots = []
    for column in range(22):
        pivot = next((row for row in range(rank, 22) if matrix[row][column]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        for row in range(22):
            if row != rank and matrix[row][column]:
                matrix[row] = [x ^ y for x, y in zip(matrix[row], matrix[rank], strict=True)]
        pivots.append(column)
        rank += 1
    assert rank == 22 and pivots == list(range(22))
    assert matrix == [[int(i == j) for j in range(22)] for i in range(22)]
    print("RETAINED_QUADRATIC_CERTIFICATE_OK rows=22 rank=22 all_shortZ_nonzero=True")
    print("RAW", [row[0] for row in candidates])
    print("RETAINED_INDICES", retained)
    print("PRIMES", [row[3] for row in candidates])
    print("RAW_PRIME_SOURCE_MAPPING_OK K28C000 -> K28R000.datum*")
    print("EXACT_PRIMALITY_ROOT_ETA_AND_STAGED_EULER_OK")


if __name__ == "__main__":
    main()
