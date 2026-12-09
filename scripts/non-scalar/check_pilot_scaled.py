#!/usr/bin/env python3
"""Independently audit the generated twenty-row signed/scaled arithmetic.

This reads the pinned source CSR rather than importing either generator.  It
recomputes the retained-column map, all signed raw coordinates, scalar clearing,
and the exact integer/rational norms.  It also parses the generated Lean files,
so a generator and its output cannot silently disagree.

This is an arithmetic audit, not a substitute for the Lean ideal-factorization
proofs at the registered primes.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import islice
import json
from math import gcd
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
NROWS, NCOLS, NKEEP, END = 149155, 92945, 92638, 20
C1 = 64023127168000
C2 = 10309553525987840512490787747
C3 = -3858878002265332645698861066081585182608
C4 = -69043295714402138353376748510210837676894689434302674
K = 3436517841995946837496929249
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
EXPECTED_SHA256 = {
    "Columns.txt": "e3579c2ac6db3a8a5259958df7ce59e01fb4b805182a79aa69175a52033e32eb",
    "RelationInput.txt": "a7b522a226bfed89bc7838319e67659ed98627b79948dae868b5e5c432072145",
    "RelationInteger.csr": "c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1",
}
AUXILIARY = {92638: 7, 92639: 11, 92640: 13}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def vp(value: int, prime: int) -> int:
    value, exponent = abs(value), 0
    require(value != 0, "vp(0)")
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent


def is_prime(value: int) -> bool:
    if value < 2:
        return False
    if value % 2 == 0:
        return value == 2
    divisor = 3
    while divisor * divisor <= value:
        if value % divisor == 0:
            return False
        divisor += 2
    return True


def sha256(path: Path) -> str:
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def integer_definition(text: str, name: str) -> int:
    match = re.search(rf"(?m)^def {name} : ℤ := \(?(-?\d+)\)?$", text)
    require(match is not None, f"missing integer definition {name}")
    return int(match.group(1))


def list_block(text: str, name: str, type_name: str) -> str:
    match = re.search(
        rf"(?ms)^def {name} : {re.escape(type_name)} := \[\s*\n?(.*?)^\s*\]", text
    )
    require(match is not None, f"missing list definition {name}")
    return match.group(1)


def coordinate_list(text: str, name: str, type_name: str) -> list[tuple[int, int]]:
    block = list_block(text, name, type_name)
    pattern = re.compile(r"\(⟨(\d+), by decide⟩,\s*\(?(-?\d+)\)?\)")
    pairs = [(int(column), int(exponent)) for column, exponent in pattern.findall(block)]
    # Each cell must be a complete coordinate, not a partial regexp match.
    require(not pattern.sub("", block).strip(" \t\r\n,"),
            f"unparsed coordinate in {name}")
    require([column for column, _ in pairs] == sorted({column for column, _ in pairs}),
            f"unsorted/duplicate coordinates in {name}")
    return pairs


def norm_factor_list(text: str, name: str) -> list[tuple[int, int]]:
    match = re.search(rf"(?m)^def {name} : List \(ℕ × ℕ\) := \[(.*)\]$", text)
    require(match is not None, f"missing norm factors {name}")
    return [(int(base), int(exponent)) for base, exponent in re.findall(
        r"\((\d+), (\d+)\)", match.group(1)
    )]


def source_data(inputs: Path):
    require({name: sha256(inputs / name) for name in EXPECTED_SHA256} == EXPECTED_SHA256,
            "a pinned source hash differs")
    columns = []
    for index, line in enumerate((inputs / "Columns.txt").read_text("ascii").splitlines()):
        position, prime, label = line.split()
        require(int(position) == index and is_prime(int(prime)), f"bad column {index}")
        require(label.startswith("r") or label in {"j1", "j2", "j3"},
                f"unknown label at column {index}")
        columns.append((int(prime), label))
    require(len(columns) == NCOLS, "wrong source column count")

    support = bytearray(NCOLS)
    raw = {row: {} for row in range(END)}
    with (inputs / "RelationInteger.csr").open("r", encoding="ascii") as source:
        require(source.readline().strip() == f"# rows {NROWS} columns {NCOLS}",
                "wrong signed CSR header")
        for row in range(NROWS):
            line = source.readline()
            require(line != "", f"premature signed CSR EOF at {row}")
            previous = -1
            for cell in line.split():
                column_string, exponent_string = cell.split(":")
                column, exponent = int(column_string), int(exponent_string)
                require(previous < column < NCOLS and exponent != 0,
                        f"bad signed coordinate {row}:{cell}")
                support[column] = 1
                if row < END:
                    raw[row][column] = exponent
                previous = column
        require(source.read(1) == "", "extra signed CSR rows")
    keep = [column for column, present in enumerate(support) if present]
    require(len(keep) == NKEEP, "signed support is not the retained column set")
    retained = {original: new for new, original in enumerate(keep)}
    relation_rows = [json.loads(line) for line in islice(
        (inputs / "RelationInput.txt").open("r", encoding="ascii"), END
    )]
    require(len(relation_rows) == END and all(len(row) == 4 for row in relation_rows),
            "bad RelationInput pilot prefix")
    return columns, retained, raw, relation_rows


def denominator_data() -> dict[int, int]:
    """The integer exponents in c1, with ramification indices where relevant."""
    answer = {
        0: 2 * vp(C1, 2), 1: vp(C1, 2),
        5: vp(C1, 5), 6: vp(C1, 5), 7: vp(C1, 5),
        8: vp(C1, 7), 9: vp(C1, 11), 10: vp(C1, 13),
        11: 2 * vp(C1, 17), 12: vp(C1, 17),
        13: vp(C1, 19), 14: 2 * vp(C1, 19),
    }
    answer.update({column: vp(C1, prime) for column, prime in AUXILIARY.items()})
    return answer


def audit(inputs: Path, proof: Path) -> dict:
    columns, retained, source_raw, relation_rows = source_data(inputs)
    data_path = proof / "NonScalar/GeneratedPilotScaled/Data.lean"
    arithmetic_path = proof / "NonScalar/GeneratedPilotScaled/Arithmetic.lean"
    data = data_path.read_text("utf-8")
    arithmetic = arithmetic_path.read_text("utf-8")
    quadratic_path = proof / "NonScalar/GeneratedQuadraticScaled.lean"
    quadratic = quadratic_path.read_text("utf-8") if quadratic_path.exists() else None
    special_path = proof / "NonScalar/GeneratedSpecial23.lean"
    special = special_path.read_text("utf-8") if special_path.exists() else None
    denominator = denominator_data()
    original_by_retained = {new: original for original, new in retained.items()}
    require(coordinate_list(data, "pilotDenominatorList", "List (Fin 92641 × ℕ)") ==
            sorted(denominator.items()), "Lean denominator differs from c1 arithmetic")
    counts = Counter()
    small_exponents = {column: set() for column in range(15)}
    for row in range(END):
        name = f"row{row:05d}"
        a, b, numerator, norm_denominator = relation_rows[row]
        require(b > 0 and gcd(a, b) == 1 and norm_denominator > 0,
                f"nonprimitive source row {row}")
        require(integer_definition(arithmetic, f"{name}_a") == a and
                integer_definition(arithmetic, f"{name}_b") == b,
                f"Lean a/b differ from source row {row}")
        if quadratic is not None:
            require(integer_definition(quadratic, f"{name}_a") == a and
                    integer_definition(quadratic, f"{name}_b") == b,
                    f"quadratic duplicate a/b differ from source row {row}")
        if special is not None:
            require(integer_definition(special, f"a{row:02d}") == a and
                    integer_definition(special, f"b{row:02d}") == b,
                    f"special-2/3 duplicate a/b differ from source row {row}")
        require(f"def {name}_den : List (Fin 92641 × ℕ) := pilotDenominatorList" in data,
                f"unexpected denominator alias at {row}")
        raw = coordinate_list(data, f"{name}_raw", "List (Fin 92641 × ℤ)")
        expected_raw = sorted((retained[original], exponent)
                              for original, exponent in source_raw[row].items())
        require(raw == expected_raw, f"signed raw coordinates differ at row {row}")

        combined = Counter(dict(raw))
        combined.update(denominator)
        expected_scaled = sorted((column, exponent) for column, exponent in combined.items()
                                 if exponent != 0)
        require(all(exponent > 0 for _, exponent in expected_scaled),
                f"negative scaled integral exponent at row {row}")
        scaled = coordinate_list(data, f"{name}_scaled", "ScaledExponentList")
        require(scaled == expected_scaled, f"scaled merge differs at row {row}")

        raw_norm = Fraction(C1 * a**3 - C2 * a*a*b + C3 * a*b*b - C4 * b**3, C1)
        require(raw_norm == Fraction(numerator, norm_denominator),
                f"raw cubic norm differs at row {row}")
        raw_product = Fraction(1)
        for column, exponent in raw:
            original = original_by_retained[column]
            prime, label = columns[original]
            if label.startswith("r"):
                require(prime >= 29, f"unsupported small ordinary prime at row {row}, column {column}")
                counts["ordinary"] += 1
            else:
                require(column < 15, f"uncertified j-labelled place at row {row}, column {column}")
            raw_product *= Fraction(prime) ** exponent
        require(raw_product == abs(raw_norm), f"raw degree-one norm product differs at row {row}")

        scaled_norm = integer_definition(arithmetic, f"{name}_scaledNorm")
        s = a * C1 - b * K
        require(s**3 + A*s*b*b + C*b**3 == scaled_norm,
                f"monic scaled norm differs at row {row}")
        require(scaled_norm * norm_denominator == numerator * C1**3,
                f"source/scaled norm relation differs at row {row}")
        if quadratic is not None:
            require(integer_definition(quadratic, f"{name}_scaledNorm") == scaled_norm,
                    f"quadratic duplicate scaled norm differs at row {row}")
        if special is not None:
            match = re.search(
                rf"private theorem norm_scaledRaw{row:02d}\s*:.*?\.natAbs = (\d+) := by",
                special, re.DOTALL)
            require(match is not None and int(match.group(1)) == abs(scaled_norm),
                    f"special-2/3 duplicate norm differs at row {row}")
        expected_factors = []
        for column, exponent in scaled:
            if column in AUXILIARY:
                base = AUXILIARY[column] ** 2
            elif column < 15:
                base = columns[column][0]
                small_exponents[column].add(exponent)
            else:
                original = original_by_retained[column]
                prime, label = columns[original]
                require(label.startswith("r") and prime >= 29,
                        f"unsupported scaled place at row {row}, column {column}")
                base = prime
            expected_factors.append((base, exponent))
        factors = norm_factor_list(arithmetic, f"{name}_normFactors")
        require(factors == expected_factors, f"norm factor coordinates differ at row {row}")
        require(all(exponent > 0 for _, exponent in factors), f"zero norm exponent at row {row}")
        product = 1
        for base, exponent in factors:
            product *= base**exponent
        require(product == abs(scaled_norm), f"scaled norm product differs at row {row}")
        counts["raw"] += len(raw)
        counts["scaled"] += len(scaled)
    return {
        "rows": END,
        "raw_coordinates": counts["raw"],
        "ordinary_coordinates": counts["ordinary"],
        "scaled_coordinates": counts["scaled"],
        "small_scaled_exponents": {str(column): sorted(values)
                                    for column, values in small_exponents.items()},
        "auxiliary_exponents": {str(column): sorted({dict(
            coordinate_list(data, f"row{row:05d}_scaled", "ScaledExponentList")
        ).get(column, 0) for row in range(END)}) for column in AUXILIARY},
        "data_sha256": sha256(data_path),
        "arithmetic_sha256": sha256(arithmetic_path),
        "input_sha256": EXPECTED_SHA256,
    }
    if quadratic is not None:
        report["quadratic_sha256"] = sha256(quadratic_path)
    if special is not None:
        report["special_2_3_sha256"] = sha256(special_path)
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, default=ROOT / ".scratch/non-scalar-pilot/input")
    parser.add_argument("--proof", type=Path, default=ROOT / "proof")
    args = parser.parse_args()
    report = audit(args.inputs, args.proof)
    print(json.dumps(report, indent=2, sort_keys=True))
    print("PASS: all twenty signed rows, scalar clears, a/b pairs and norm products agree.")


if __name__ == "__main__":
    main()
