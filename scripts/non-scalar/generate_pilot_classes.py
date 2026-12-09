#!/usr/bin/env python3
"""Replay literal signed pilot rows and emit FullData.A row certificates.

Only the hash-locked Columns.txt and RelationInteger.csr are data inputs.  The
full signed CSR is scanned to recover retained columns; parity is never used as
an exponent or as a signed proof.  Each generated theorem independently reduces
one FullData.rowCode literal, maps its entries through FullData.keep, and carries
omitted-coordinate zero through NonScalar.ClassRowBridge.

--check regenerates in memory and requires byte equality; no manifest is used.
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[2]
INPUT = Path(".scratch/non-scalar-pilot/input")
OUTPUT = Path("proof/NonScalar/ClassRowCertificate.lean")
EXPECTED_SHA256 = {
    "Columns.txt": "e3579c2ac6db3a8a5259958df7ce59e01fb4b805182a79aa69175a52033e32eb",
    "RelationInteger.csr": "c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1",
}
NROWS, NCOLS, NKEEP, PILOT = 149155, 92945, 92638, 20
PILOT_ENTRIES = 434


class GenerationError(Exception):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise GenerationError(message)


def digest(path: Path) -> str:
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def audit_columns(input_dir: Path) -> list[str]:
    columns: list[str] = []
    labels = re.compile(r"(?:r(?:0|[1-9][0-9]*)|j[123])")
    for original, line in enumerate((input_dir / "Columns.txt").read_text(encoding="ascii").splitlines()):
        fields = line.split()
        require(len(fields) == 3, f"bad column line {original}")
        position, prime, label = fields
        require(position == str(original), f"nonconsecutive original column {position}")
        require(int(prime) >= 2 and labels.fullmatch(label) is not None,
                f"bad pinned column label at {original}")
        columns.append(f"{prime}:{label}")
    require(len(columns) == NCOLS, f"wrong original column count {len(columns)}")
    return columns


def audit_csr(input_dir: Path, rows: int) -> tuple[list[list[tuple[int, int, int]]], list[int]]:
    """Return pilot (original, retained, signed exponent) triples and the keep map."""
    require(0 < rows <= PILOT, "row count must be in [1,20]")
    columns = audit_columns(input_dir)
    support = bytearray(NCOLS)
    pilot: list[list[tuple[int, int, int]]] = [[] for _ in range(rows)]
    count = 0
    path = input_dir / "RelationInteger.csr"
    with path.open(encoding="ascii") as handle:
        header = handle.readline().split()
        require(header == ["#", "rows", str(NROWS), "columns", str(NCOLS)],
                f"wrong RelationInteger header: {header}")
        for row in range(NROWS):
            line = handle.readline()
            require(line != "", f"CSR ended at row {row}")
            previous = -1
            for cell in line.split():
                original_text, separator, exponent_text = cell.partition(":")
                require(separator == ":", f"bad CSR cell at row {row}: {cell}")
                original, exponent = int(original_text), int(exponent_text)
                require(previous < original < NCOLS and exponent != 0,
                        f"noncanonical signed CSR entry at row {row}: {cell}")
                field = 2 * abs(exponent) + (1 if exponent < 0 else 0)
                require(2 <= field < 32, f"exponent does not fit packed field at row {row}")
                support[original] = 1
                previous = original
            count += 1
        require(handle.read(1) == "", "extra data after declared CSR rows")
    require(count == NROWS, f"wrong signed CSR row count {count}")
    keep = [original for original, present in enumerate(support) if present]
    require(len(keep) == NKEEP, f"wrong signed support size {len(keep)}")
    inverse = {original: retained for retained, original in enumerate(keep)}

    # Rewind and retain the exact signed entries only after the global support is known.
    with path.open(encoding="ascii") as handle:
        handle.readline()
        for row in range(rows):
            for cell in handle.readline().split():
                original_text, exponent_text = cell.split(":", 1)
                original, exponent = int(original_text), int(exponent_text)
                require(original in inverse, f"unretained nonzero entry at row {row}, column {original}")
                require(columns[original], f"missing pinned column at {original}")
                pilot[row].append((original, inverse[original], exponent))
    if rows == PILOT:
        require(sum(map(len, pilot)) == PILOT_ENTRIES,
                "wrong total number of pilot nonzero entries")
    return pilot, keep


def lean_int(value: int) -> str:
    return f"({value})" if value < 0 else str(value)


def render(input_dir: Path, rows: int) -> tuple[str, dict[str, str]]:
    hashes = {}
    for name, expected in EXPECTED_SHA256.items():
        actual = digest(input_dir / name)
        require(actual == expected, f"pinned input SHA-256 mismatch for {name}: {actual}")
        hashes[str(input_dir / name)] = actual
    pilot, _ = audit_csr(input_dir, rows)
    out = [
        "-- Generated by scripts/non-scalar/generate_pilot_classes.py; do not edit.",
        f"-- Exact signed retained rows 0 through {rows - 1}; zero-based Fin values.",
        "-- Independent source hashes (data only; these comments are not proof inputs):",
    ]
    for name in EXPECTED_SHA256:
        out.append(f"-- {name}: {hashes[str(input_dir / name)]}")
    out += [
        "import NonScalar.ClassRowBridge",
        "",
        "namespace Elkies28.NonScalar.ClassRowCertificate",
        "",
        "open Elkies28.PackedCSR Elkies28.NonScalar.ClassRowBridge K28NonScalar",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 10000000",
        "",
    ]
    for row, entries in enumerate(pilot):
        prefix = f"row{row:05d}"
        out.append(f"/-- All {len(entries)} signed nonzero entries of actual FullData row {row}. -/")
        out.append(f"def {prefix}_signed : List (Fin 92638 × ℤ) := [")
        for offset, (original, retained, exponent) in enumerate(entries):
            suffix = "," if offset + 1 < len(entries) else ""
            out.append(f"  (⟨{retained}, by decide⟩, {lean_int(exponent)}){suffix} -- original {original}")
        out += [
            "]",
            "",
            f"/-- The one literal packed CSR row decodes to this signed list after FullData.keep. -/",
            f"theorem {prefix}_decode :",
            f"    decode 131072 32 (FullData.rowCode {row}) = encodeSignedRow {prefix}_signed := by",
            "  decide +kernel",
            "",
            f"theorem {prefix}_nodup : ({prefix}_signed.map Prod.fst).Nodup := by",
            "  decide +kernel",
            "",
            f"/-- Exact actual matrix row; omitted original coordinates are zero. -/",
            f"theorem {prefix}_A_row : FullData.A.row ⟨{row}, by decide⟩ = sparseRow {prefix}_signed := by",
            f"  apply A_row_eq_sparseRow_of_encode_decode (i := ⟨{row}, by decide⟩) {prefix}_signed",
            f"  · simpa only [FullData.rowCode] using {prefix}_decode",
            f"  · exact {prefix}_nodup",
            "",
            f"theorem {prefix}_A : FullData.A ⟨{row}, by decide⟩ = sparseRow {prefix}_signed :=",
            f"  {prefix}_A_row",
            "",
        ]
    out += [
        f"/-- The bounded source replay covers exactly rows [0,{rows}); no class relation is asserted here. -/",
        f"def coveredRowCount : ℕ := {rows}",
        "",
        "#print axioms Elkies28.NonScalar.ClassRowCertificate.row00000_A_row",
        "",
        "end Elkies28.NonScalar.ClassRowCertificate",
        "",
    ]
    return "\n".join(out), hashes


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="require byte-identical replay")
    parser.add_argument("--rows", type=int, default=PILOT, help="number of initial rows (default 20)")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    input_dir = ROOT / INPUT
    text, _ = render(input_dir, args.rows)
    target = ROOT / args.output
    if args.check:
        require(target.is_file(), f"output missing: {target}")
        require(target.read_text(encoding="utf-8") == text, f"replay differs: {target}")
        print(f"ok: {target} replays {args.rows} literal signed rows")
        return
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {target} ({args.rows} literal signed rows)")


if __name__ == "__main__":
    try:
        main()
    except GenerationError as error:
        raise SystemExit(f"generation failed: {error}") from error
