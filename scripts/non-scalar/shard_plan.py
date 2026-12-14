#!/usr/bin/env python3
"""Build an authenticated source plan for a genuine non-scalar row interval.

This is an exact external arithmetic/data check, not a Lean proof.  The global
retained-column mapping is always derived from all 149155 signed CSR rows.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
INPUT = ROOT / ".scratch" / "non-scalar-pilot" / "input"
EXPECTED = {
    "Columns.txt": "e3579c2ac6db3a8a5259958df7ce59e01fb4b805182a79aa69175a52033e32eb",
    "RelationInput.txt": "a7b522a226bfed89bc7838319e67659ed98627b79948dae868b5e5c432072145",
    "RelationInteger.csr": "c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1",
}
ROWS = 149155
RAW_COLUMNS = 92945
RETAINED_COLUMNS = 92638
NON_SCALAR_ROWS = 133640
C1 = 64023127168000
K = 3436517841995946837496929249
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
C1_VALUATION = {2: 10, 5: 3, 7: 2, 11: 1, 13: 2, 17: 2, 19: 1}

# original raw column: (retained column, rational prime, ramification index,
# family, theta root where the main Kummer model supplies one)
SPECIAL = {
    0: (0, 2, 2, "twoFirst", 1),
    1: (1, 2, 1, "twoSecond", 0),
    2: (2, 3, 1, "threeFirst", 2),
    3: (3, 3, 1, "threeSecond", 1),
    4: (4, 3, 1, "threeThird", 0),
    5: (5, 5, 1, "fiveFirst", 1),
    6: (6, 5, 1, "fiveSecond", 3),
    7: (7, 5, 1, "fiveThird", 2),
    8: (8, 7, 1, "sevenLinear", 3),
    9: (9, 11, 1, "elevenLinear", 8),
    10: (10, 13, 1, "thirteenLinear", 4),
    11: (11, 17, 2, "seventeenRamified", 15),
    12: (12, 17, 1, "seventeenSimple", 4),
    13: (13, 19, 1, "nineteenSimple", 18),
    14: (14, 19, 2, "nineteenRamified", 10),
    4899: (4899, 48463, 2, "large48463Ramified", 5956),
    4900: (4900, 48463, 1, "large48463Simple", 36551),
}
AUXILIARY = (
    (92638, 7, "quadraticSeven"),
    (92639, 11, "quadraticEleven"),
    (92640, 13, "quadraticThirteen"),
)


def fail(message: str) -> None:
    raise RuntimeError(message)


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def source_hashes() -> dict[str, str]:
    result = {}
    for name, expected in EXPECTED.items():
        path = INPUT / name
        if not path.is_file():
            fail(f"missing pinned input: {path}")
        actual = sha256(path)
        if actual != expected:
            fail(f"pinned input hash mismatch for {name}: {actual}")
        result[name] = actual
    return result


def read_columns() -> list[tuple[int, str]]:
    columns = []
    with (INPUT / "Columns.txt").open() as stream:
        for line_number, line in enumerate(stream, 1):
            fields = line.split()
            if len(fields) != 3:
                fail(f"Columns.txt:{line_number}: expected three fields")
            original, p, label = int(fields[0]), int(fields[1]), fields[2]
            if original != line_number - 1 or p < 2:
                fail(f"Columns.txt:{line_number}: invalid index/prime")
            columns.append((p, label))
    if len(columns) != RAW_COLUMNS:
        fail(f"wrong raw column count: {len(columns)}")
    for original, (p, label) in enumerate(columns):
        if original in SPECIAL:
            expected = SPECIAL[original]
            if p != expected[1] or not label.startswith("j"):
                fail(f"special column {original} disagrees with Columns.txt")
        elif not label.startswith("r") or not label[1:].isdigit():
            fail(f"ordinary column {original} lacks a raw root label: {label}")
    return columns


def read_row_inputs(start: int, stop: int) -> dict[int, tuple[int, int, int, int]]:
    selected = {}
    with (INPUT / "RelationInput.txt").open() as stream:
        for i, line in enumerate(stream):
            values = json.loads(line)
            if len(values) != 4 or any(type(x) is not int for x in values):
                fail(f"RelationInput row {i}: expected four integers")
            a, b, n, d = values
            if (i < NON_SCALAR_ROWS) != (b > 0):
                fail(f"row {i}: non-scalar/scalar boundary mismatch")
            if d <= 0 or n == 0:
                fail(f"row {i}: invalid norm numerator/denominator")
            if start <= i < stop:
                if not (0 < b and math.gcd(a, b) == 1):
                    fail(f"row {i}: invalid genuine row a,b")
                selected[i] = (a, b, n, d)
        if i != ROWS - 1:
            fail(f"wrong RelationInput row count: {i + 1}")
    if sorted(selected) != list(range(start, stop)):
        fail("selected RelationInput rows do not equal the requested interval")
    return selected


def read_csr(start: int, stop: int):
    kept = bytearray(RAW_COLUMNS)
    selected: dict[int, list[tuple[int, int]]] = {}
    total_nnz = 0
    with (INPUT / "RelationInteger.csr").open() as stream:
        header = stream.readline().split()
        if header != ["#", "rows", str(ROWS), "columns", str(RAW_COLUMNS)]:
            fail(f"unexpected CSR header: {header}")
        for i in range(ROWS):
            line = stream.readline()
            if not line:
                fail(f"CSR ended before row {i}")
            entries = []
            previous = -1
            for token in line.split():
                fields = token.split(":")
                if len(fields) != 2:
                    fail(f"CSR row {i}: malformed cell {token}")
                original, exponent = int(fields[0]), int(fields[1])
                if not (0 <= original < RAW_COLUMNS) or original <= previous:
                    fail(f"CSR row {i}: non-increasing/out-of-range column")
                if exponent == 0 or not (-15 <= exponent <= 15):
                    fail(f"CSR row {i}: invalid signed exponent {exponent}")
                if 2 * abs(exponent) + (exponent < 0) >= 32:
                    fail(f"CSR row {i}: exponent exceeds packed certificate field")
                previous = original
                kept[original] = 1
                entries.append((original, exponent))
                total_nnz += 1
            if start <= i < stop:
                selected[i] = entries
        if stream.read():
            fail("CSR contains data after the declared row count")
    if sum(kept) != RETAINED_COLUMNS or total_nnz != 2848019:
        fail("global signed-support/nonzero totals do not match the pinned matrix")
    retained_originals = [i for i, present in enumerate(kept) if present]
    retained_of_original = {}
    for retained, original in enumerate(retained_originals):
        retained_of_original[original] = retained
    if sorted(selected) != list(range(start, stop)):
        fail("selected CSR rows do not equal the requested interval")
    return selected, retained_originals, retained_of_original


def raw_prime_data(original: int, columns: list[tuple[int, str]]):
    p, label = columns[original]
    if original in SPECIAL:
        retained, special_p, ramification, family, root = SPECIAL[original]
        if p != special_p:
            fail(f"column {original}: special prime mismatch")
        return retained, p, ramification, family, root
    return None, p, 1, "ordinary", int(label[1:])


def build_plan(start: int, stop: int) -> dict:
    hashes = source_hashes()
    columns = read_columns()
    inputs = read_row_inputs(start, stop)
    csr, retained_originals, retained_of_original = read_csr(start, stop)
    for original, retained, _p, _ramification, _family, _root in (
        (original, *raw_prime_data(original, columns)) for original in SPECIAL
    ):
        if retained_of_original.get(original) != retained:
            fail(f"special retained position mismatch at original {original}")
    rows = []
    for i in range(start, stop):
        a, b, n, d = inputs[i]
        raw_entries = []
        numerator, denominator = 1, 1
        for original, exponent in csr[i]:
            retained, p, ramification, family, root = raw_prime_data(original, columns)
            if retained is None:
                retained = retained_of_original[original]
            if exponent > 0:
                numerator *= p ** exponent
            else:
                denominator *= p ** (-exponent)
            correction = ramification * C1_VALUATION.get(p, 0)
            scaled_exponent = exponent + correction
            if scaled_exponent < 0:
                fail(f"row {i}, column {original}: negative scaled ideal exponent")
            raw_entries.append({
                "original": original,
                "retained": retained,
                "exponent": exponent,
                "p": p,
                "root": root,
                "rootModel": (
                    "rawAlpha" if family == "ordinary" else
                    "eta" if family.startswith("five") or family in
                    {"sevenLinear", "elevenLinear", "thirteenLinear"} else
                    "theta"
                ),
                "ramificationIndex": ramification,
                "c1Correction": correction,
                "scaledExponent": scaled_exponent,
                "family": family,
            })
        if numerator * d != abs(n) * denominator:
            fail(f"row {i}: signed raw prime product does not equal |n/d|")
        raw_by_original = dict(csr[i])
        scaled_entries = []
        # Scaling by c1 creates denominator-induced entries even when the raw
        # principal ideal had exponent zero at that place (for example the
        # baseline exponent 20 at the ramified place above 2).
        denominator_originals = {
            original for original, data in SPECIAL.items()
            if data[2] * C1_VALUATION.get(data[1], 0) > 0
        }
        for original in sorted(set(raw_by_original) | denominator_originals):
            retained, p, ramification, family, root = raw_prime_data(original, columns)
            if retained is None:
                retained = retained_of_original[original]
            correction = ramification * C1_VALUATION.get(p, 0)
            raw_exponent = raw_by_original.get(original, 0)
            scaled_exponent = raw_exponent + correction
            if scaled_exponent:
                scaled_entries.append({
                    "original": original,
                    "retained": retained,
                    "exponent": scaled_exponent,
                    "rawExponent": raw_exponent,
                    "rawPresent": original in raw_by_original,
                    "p": p,
                    "root": root,
                    "rootModel": (
                        "rawAlpha" if family == "ordinary" else
                        "eta" if family.startswith("five") or family in
                        {"sevenLinear", "elevenLinear", "thirteenLinear"} else
                        "theta"
                    ),
                    "ramificationIndex": ramification,
                    "c1Correction": correction,
                    "family": family,
                    "inertiaDegree": 1,
                    "kind": "raw" if original in raw_by_original else "denominator",
                })
        for retained, p, family in AUXILIARY:
            exponent = C1_VALUATION[p]
            scaled_entries.append({
                "original": None,
                "retained": retained,
                "exponent": exponent,
                "p": p,
                "root": None,
                "rootModel": None,
                "ramificationIndex": 1,
                "c1Correction": exponent,
                "family": family,
                "inertiaDegree": 2,
                "kind": "auxiliary",
            })
        scaled_entries.sort(key=lambda entry: entry["retained"])
        if any(entry["exponent"] <= 0 for entry in scaled_entries):
            fail(f"row {i}: scaled support is not strictly positive")
        if len({entry["retained"] for entry in scaled_entries}) != len(scaled_entries):
            fail(f"row {i}: duplicate retained position after denominator merge")
        s = a * C1 - b * K
        scaled_norm = s ** 3 + A * s * b ** 2 + C * b ** 3
        if scaled_norm * d != n * C1 ** 3:
            fail(f"row {i}: exact scaled norm identity failed")
        norm_product = 1
        for entry in scaled_entries:
            norm_product *= p_power(entry["p"], entry["inertiaDegree"] * entry["exponent"])
        if norm_product != abs(scaled_norm):
            fail(f"row {i}: scaled ideal-norm factorization failed")
        rows.append({
            "row": i,
            "a": a,
            "b": b,
            "normNumerator": n,
            "normDenominator": d,
            "scaledLinear": s,
            "scaledNorm": scaled_norm,
            "rawEntries": raw_entries,
            "scaledEntries": scaled_entries,
        })
    return {
        "schema": "elkies28-non-scalar-source-plan-v1",
        "generatorSha256": sha256(Path(__file__).resolve()),
        "replayDataSha256": sha256(ROOT / "scripts" / "non-scalar" / "replay_data.py"),
        "sources": hashes,
        "dimensions": {
            "rows": ROWS,
            "rawColumns": RAW_COLUMNS,
            "retainedColumns": RETAINED_COLUMNS,
            "nonScalarRows": NON_SCALAR_ROWS,
            "auxiliaryColumns": 3,
        },
        "start": start,
        "stop": stop,
        "rowNumbers": list(range(start, stop)),
        "constants": {"c1": C1, "k": K, "A": A, "C": C},
        "rows": rows,
        "summary": {
            "rowCount": len(rows),
            "rawEntryCount": sum(len(row["rawEntries"]) for row in rows),
            "scaledEntryCount": sum(len(row["scaledEntries"]) for row in rows),
            "ordinaryScaledEntryCount": sum(
                entry["family"] == "ordinary" for row in rows for entry in row["scaledEntries"]
            ),
            "maximumRawEntries": max(map(lambda row: len(row["rawEntries"]), rows)),
            "maximumScaledEntries": max(map(lambda row: len(row["scaledEntries"]), rows)),
            "usedRetainedColumns": sorted({
                entry["retained"] for row in rows for entry in row["rawEntries"]
            }),
        },
        "proofBoundary": "Exact external source/arithmetic plan only; not a Lean theorem or ideal-factorization proof.",
    }


def p_power(p: int, exponent: int) -> int:
    return p ** exponent


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--start", type=int, required=True)
    parser.add_argument("--stop", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not (0 <= args.start < args.stop <= NON_SCALAR_ROWS):
        fail("require 0 <= start < stop <= 133640")
    plan = build_plan(args.start, args.stop)
    encoded = (json.dumps(plan, indent=2, sort_keys=True) + "\n").encode()
    output = args.output.resolve()
    if args.check:
        if not output.is_file() or output.read_bytes() != encoded:
            fail(f"checked regeneration differs or is missing: {output}")
    else:
        output.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        temporary = output.with_suffix(output.suffix + ".tmp")
        temporary.write_bytes(encoded)
        os.replace(temporary, output)
        os.chmod(output, 0o600)
    print(json.dumps({
        "start": args.start,
        "stop": args.stop,
        "output": str(output),
        "sha256": hashlib.sha256(encoded).hexdigest(),
        "check": args.check,
        **plan["summary"],
        "usedRetainedColumns": len(plan["summary"]["usedRetainedColumns"]),
    }, indent=2))


if __name__ == "__main__":
    main()
