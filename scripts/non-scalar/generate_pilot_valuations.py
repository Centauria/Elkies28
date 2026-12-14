#!/usr/bin/env python3
"""Generate generic RawKummer valuations for ordinary pilot-row entries.

The signed CSR and RelationInput are read independently of the lookup TSV.  The
Pilot000020 manifest supplies theorem names only after every corresponding
Datum, original/retained coordinate, root, exponent, and exact scaled norm has
been checked against those pinned sources and the actual roots/*.lean files.
The theorem for row 8, original column 16 has exponent two because that is the
actual datum; the other 251 ordinary entries have exponent one.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
INPUT = Path(".scratch/non-scalar-pilot/input")
PILOT_MANIFEST = Path("proof/NonScalar/GeneratedLookup/Pilot000020.manifest.json")
OUTPUT = Path("proof/NonScalar/GeneratedPilotValuations.lean")
MANIFEST = Path("proof/NonScalar/GeneratedPilotValuations.manifest.json")
CHUNK_DIR = Path("proof/NonScalar/GeneratedPilotValuations")
CHUNKS = tuple((row, row + 1) for row in range(20))
NROWS, NCOLS, NKEEP, NONSCALAR = 149155, 92945, 92638, 133640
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
GENERATOR = Path("scripts/non-scalar/generate_pilot_valuations.py")


class GenerationError(Exception):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise GenerationError(message)


def sha256_file(path: Path) -> str:
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def lean_int(value: int) -> str:
    return f"({value})" if value < 0 else str(value)


def prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    divisor = 3
    while divisor * divisor <= n:
        if n % divisor == 0:
            return False
        divisor += 2
    return True


def valuation(value: int, p: int) -> int:
    require(value != 0, "zero scaled norm")
    exponent = 0
    value = abs(value)
    while value % p == 0:
        exponent += 1
        value //= p
    return exponent


def load_columns(input_dir: Path) -> tuple[list[tuple[int, int | None]], dict[int, bool]]:
    columns: list[tuple[int, int | None]] = []
    primality: dict[int, bool] = {}
    for original, line in enumerate((input_dir / "Columns.txt").read_text(encoding="ascii").splitlines()):
        position, p_text, label = line.split()
        require(int(position) == original, f"nonconsecutive original column {position}")
        p = int(p_text)
        if p not in primality:
            primality[p] = prime(p)
        require(primality[p], f"composite rational prime at original {original}: {p}")
        if label.startswith("r"):
            require(label[1:].isdigit(), f"bad raw root label at original {original}")
            root = int(label[1:])
            require(0 <= root < p and C1 % p != 0, f"bad ordinary label at original {original}")
        else:
            require(re.fullmatch(r"j[123]", label) is not None, f"bad special label at original {original}")
            root = None
        columns.append((p, root))
    require(len(columns) == NCOLS, f"wrong original-column count {len(columns)}")
    require(sum(root is not None for _, root in columns) == 92928, "wrong ordinary-column count")
    return columns, primality


def load_data(root: Path, columns: list[tuple[int, int | None]]) -> dict[int, dict[str, Any]]:
    """Independently reconcile all 92928 ordinary Datums with Columns.txt."""
    pattern = re.compile(
        r"(?m)^def datum(\d{3}) : Datum :=\s*\n"
        r"\s*⟨(\d+), (\d+), (\d+), (\d+),"
    )
    data: dict[int, dict[str, Any]] = {}
    paths = sorted(root.glob("proof/roots/K28[QRZ]*.lean"))
    require(paths, "no root Datum files found")
    for path in paths:
        for match in pattern.finditer(path.read_text(encoding="utf-8")):
            suffix, original, p, root_value, translated = map(int, match.groups())
            require(original not in data, f"duplicate Datum at original {original}")
            require(0 <= original < NCOLS, f"out-of-range Datum original {original}")
            column_p, column_root = columns[original]
            require(column_root is not None, f"Datum points at special original {original}")
            require((p, root_value) == (column_p, column_root),
                    f"Datum/column mismatch at original {original}")
            require((-C1 * root_value - K) % p == translated % p,
                    f"model-change mismatch at original {original}")
            require((translated**3 + A * translated + C) % p == 0,
                    f"translated root mismatch at original {original}")
            data[original] = {
                "module": path.stem,
                "name": f"datum{suffix:03d}",
                "raw_column": original,
                "rational_prime": p,
                "raw_root": root_value,
                "translated_root": translated,
            }
    require(len(data) == 92928, f"wrong full Datum count {len(data)}")
    return data


def audit_full_sources(root: Path, input_dir: Path) -> tuple[dict[tuple[int, int], int], dict[int, tuple[int, int]], dict[int, list[Any]], dict[str, str]]:
    hashes: dict[str, str] = {}
    for name, expected in EXPECTED_SHA256.items():
        actual = sha256_file(input_dir / name)
        require(actual == expected, f"pinned input SHA-256 mismatch: {name}: {actual}")
        hashes[str(input_dir / name)] = actual
    columns, _ = load_columns(input_dir)
    data = load_data(root, columns)

    raw_rows: dict[int, list[Any]] = {}
    raw_count = 0
    with (input_dir / "RelationInput.txt").open(encoding="ascii") as handle:
        for row, line in enumerate(handle):
            values = json.loads(line)
            require(isinstance(values, list) and len(values) == 4 and
                    all(type(value) is int for value in values), f"bad RelationInput row {row}")
            a, b, n, d = values
            require(d > 0, f"nonpositive norm denominator at row {row}")
            require((b > 0) if row < NONSCALAR else (b == 0), f"bad b at row {row}")
            if row < 20:
                require(b > 0, f"expected non-scalar pilot row {row}")
                raw_rows[row] = values
            raw_count += 1
    require(raw_count == NROWS and len(raw_rows) == 20, f"wrong RelationInput row count {raw_count}")

    support = bytearray(NCOLS)
    signed: dict[tuple[int, int], int] = {}
    count = 0
    with (input_dir / "RelationInteger.csr").open(encoding="ascii") as handle:
        header = handle.readline().split()
        require(header == ["#", "rows", str(NROWS), "columns", str(NCOLS)],
                f"wrong RelationInteger header: {header}")
        for row in range(NROWS):
            line = handle.readline()
            require(line != "", f"CSR ended at row {row}")
            previous = -1
            for cell in line.split():
                original_text, exponent_text = cell.split(":", 1)
                original, exponent = int(original_text), int(exponent_text)
                require(previous < original < NCOLS and exponent != 0,
                        f"invalid signed entry at row {row}: {cell}")
                support[original] = 1
                if row < 20:
                    signed[row, original] = exponent
                previous = original
            count += 1
        require(handle.read(1) == "", "extra data after declared CSR rows")
    require(count == NROWS, "wrong signed CSR row count")
    keep = tuple(original for original, present in enumerate(support) if present)
    require(len(keep) == NKEEP, f"wrong signed support size {len(keep)}")
    inverse = {original: retained for retained, original in enumerate(keep)}
    return signed, inverse, raw_rows, hashes


def collect(root: Path, input_dir: Path) -> tuple[list[dict[str, Any]], dict[int, dict[str, Any]], dict[str, str]]:
    signed, inverse, raw_rows, hashes = audit_full_sources(root, input_dir)
    columns, _ = load_columns(input_dir)
    data = load_data(root, columns)
    source = json.loads((root / PILOT_MANIFEST).read_text(encoding="utf-8"))
    require(source.get("schema") == "elkies28-independent-pilot-lookup-v1", "unexpected pilot manifest schema")
    require(source.get("row_range", {}).get("start") == 0 and
            source.get("row_range", {}).get("stop") == 20, "pilot range is not [0,20)")
    entries = source["entries"]
    require(len(entries) == 434, f"pilot manifest entry count {len(entries)} != 434")
    require({(entry["row"], entry["original"]) for entry in entries} == set(signed),
            "pilot manifest coordinates differ from independent signed CSR")
    rows: dict[int, dict[str, Any]] = {}
    output: list[dict[str, Any]] = []
    for row in range(20):
        a, b, n, d = raw_rows[row]
        s = a * C1 - b * K
        norm = s**3 + A * s * b**2 + C * b**3
        raw_norm = C1 * a**3 - C2 * a**2 * b + C3 * a * b**2 - C4 * b**3
        require(norm == C1**2 * raw_norm, f"scaled/raw polynomial norm mismatch at row {row}")
        require(norm * d == n * C1**3, f"RelationInput norm identity mismatch at row {row}")
        rows[row] = {
            "row": row, "a": a, "b": b, "s": s, "scaled_norm": str(norm),
            "norm_numerator": n, "norm_denominator": d,
            "ordinary_count": 0,
        }
    for entry in entries:
        row, original, retained, exponent = (entry[key] for key in ("row", "original", "retained", "exponent"))
        require(0 <= row < 20 and (row, original) in signed, "manifest entry outside independent pilot")
        require(signed[row, original] == exponent, f"exponent mismatch at row {row}, original {original}")
        require(inverse[original] == retained, f"retained mapping mismatch at original {original}")
        p, root_value = columns[original]
        column = entry["column"]
        require(column == {"label": (f"r{root_value}" if root_value is not None else column["label"]),
                           "rational_prime": p, "raw_root": root_value},
                f"column key mismatch at original {original}")
        if root_value is None:
            require("datum" not in entry, f"special entry unexpectedly has Datum at original {original}")
            continue
        expected = data[original]
        require(entry.get("datum") == expected, f"audited Datum identity mismatch at original {original}")
        require(exponent > 0 and b_not_divisible(raw_rows[row][1], p), f"bad ordinary unit condition at original {original}")
        a, b = raw_rows[row][:2]
        require((a + b * root_value) % p == 0, f"raw root mismatch at row {row}, original {original}")
        norm = int(rows[row]["scaled_norm"])
        require(valuation(norm, p) == exponent,
                f"exact scaled-norm valuation mismatch at row {row}, original {original}")
        require(entry["ordinary_prime_theorem"].startswith(
                    "Elkies28.NonScalar.GeneratedLookup.Pilot000020.row"),
                f"unexpected ordinary prime theorem name at original {original}")
        item = dict(expected)
        item.update({
            "row": row, "original": original, "retained": retained, "exponent": exponent,
            "raw_root_congruence": f"({a}) + ({b}) * ({root_value}) ≡ 0 (mod {p})",
            "scaled_norm_valuation": valuation(norm, p),
            "ordinary_prime_theorem": entry["ordinary_prime_theorem"],
        })
        output.append(item)
        rows[row]["ordinary_count"] += 1
    require(len(output) == 252, f"ordinary count {len(output)} != 252")
    require(sum(item["exponent"] == 1 for item in output) == 251, "expected exactly 251 exponent-one entries")
    exceptional = [(item["row"], item["original"], item["exponent"]) for item in output if item["exponent"] != 1]
    require(exceptional == [(8, 16, 2)], f"unexpected non-unit ordinary exponents: {exceptional}")
    hashes[str(PILOT_MANIFEST)] = sha256_file(root / PILOT_MANIFEST)
    return output, rows, hashes


def b_not_divisible(b: int, p: int) -> bool:
    return b % p != 0


def stem(item: dict[str, Any]) -> str:
    return f"row{item['row']:05d}_{item['retained']:05d}"


def namespace(start: int, stop: int) -> str:
    return f"Elkies28.NonScalar.GeneratedPilotValuations.Rows{start:03d}{stop:03d}"


def datum_name(item: dict[str, Any]) -> str:
    return f"Elkies28.{item['module']}.{item['name']}"


def render_chunk(start: int, stop: int, entries: list[dict[str, Any]], rows: dict[int, dict[str, Any]]) -> bytes:
    ns = namespace(start, stop)
    lines = [
        "-- Generated independently by scripts/non-scalar/generate_pilot_valuations.py; do not edit.",
        f"-- Generic RawKummer certificates for ordinary entries in actual signed rows {start} through {stop - 1}.",
        "-- Actual b and actual norm valuation are used; no TSV-derived membership assumption is made.",
        "import NonScalar.GeneratedLookup.Pilot000020",
        "import NonScalar.PrimeBridge",
        "import NonScalar.RawArithmetic",
        "import RawKummer",
        "",
        "open Polynomial NumberField IsDedekindDomain",
        "",
        f"namespace {ns}",
        "",
        "noncomputable section",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 10000000",
        "",
        "open Elkies28.K28CompactRoot Elkies28.K28RowSixteen",
        "open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.RawArithmetic",
        "",
    ]
    for row in range(start, stop):
        record = rows[row]
        a, b, s, norm = (record[key] for key in ("a", "b", "s", "scaled_norm"))
        lines.extend([
            f"/-- Actual coefficients of RelationInput row {row}; s = a*c1-b*k. -/",
            f"def row{row:05d}_a : ℤ := {lean_int(a)}",
            f"def row{row:05d}_b : ℤ := {lean_int(b)}",
            "",
            f"/-- Exact norm via norm_scaledRaw and rawLinearNorm (s = {s}). -/",
            f"theorem row{row:05d}_scaledNorm : Algebra.norm ℤ",
            f"    (scaledRaw row{row:05d}_a row{row:05d}_b) = {lean_int(int(norm))} := by",
            "  rw [norm_scaledRaw]",
            f"  norm_num [rawLinearNorm, row{row:05d}_a, row{row:05d}_b,",
            "    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]",
            "",
        ])
    for item in entries:
        row, original, retained, p, root_value, exponent = (
            item[key] for key in ("row", "original", "retained", "rational_prime", "raw_root", "exponent")
        )
        a_name, b_name = f"row{row:05d}_a", f"row{row:05d}_b"
        name, datum = stem(item), datum_name(item)
        prime_theorem = item["ordinary_prime_theorem"]
        lines.extend([
            f"/-- Original {original}, retained {retained}: p={p}, rawRoot={root_value}, actual exponent {exponent}. -/",
            f"theorem {name}_multiplicity : multiplicity ({datum}.primeIdeal.asIdeal)",
            f"    (Ideal.span {{scaledRaw {a_name} {b_name}}}) = {exponent} := by",
            f"  rw [datum_primeIdeal_eq_certOfDatum {datum} ⟨{original}, by decide⟩]",
            f"  apply Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert {a_name} {b_name}",
            f"    (Or.inl (by norm_num [{a_name}]))",
            f"    (certOfDatum {datum} ⟨{original}, by decide⟩)",
            f"  · change ¬ ({p} : ℤ) ∣ {b_name}",
            f"    norm_num [{b_name}]",
            f"  · change ({a_name} : ZMod {p}) + ({b_name} : ZMod {p}) * ({root_value} : ZMod {p}) = 0",
            f"    norm_num [{a_name}, {b_name}]",
            "    decide +kernel",
            f"  · rw [row{row:05d}_scaledNorm]",
            f"    change {p} ^ {exponent} ∣ ({lean_int(int(rows[row]['scaled_norm']))} : ℤ).natAbs",
            "    norm_num",
            f"  · rw [row{row:05d}_scaledNorm]",
            f"    change ¬ {p} ^ ({exponent} + 1) ∣ ({lean_int(int(rows[row]['scaled_norm']))} : ℤ).natAbs",
            "    norm_num",
            "",
            f"/-- Exact ideal-power divisibility obtained from pow_multiplicity_dvd. -/",
            f"theorem {name}_pow_dvd : {datum}.primeIdeal.asIdeal ^ {exponent} ∣",
            f"    Ideal.span {{scaledRaw {a_name} {b_name}}} := by",
            f"  rw [← {name}_multiplicity]",
            "  exact pow_multiplicity_dvd _ _",
            "",
            f"/-- Membership in the exact ideal power, via Ideal.dvd_iff_le. -/",
            f"theorem {name}_pow_mem : scaledRaw {a_name} {b_name} ∈",
            f"    {datum}.primeIdeal.asIdeal ^ {exponent} := by",
            "  apply (Ideal.span_singleton_le_iff_mem _).mp",
            "  apply Ideal.dvd_iff_le.mp",
            f"  rw [← {name}_multiplicity]",
            "  exact pow_multiplicity_dvd _ _",
            "",
            f"/-- The retained ordinary prime really has rational absolute norm {p}. -/",
            f"theorem {name}_retained_absNorm :",
            f"    (K28OrdinaryPresentation.ordinaryPrime ⟨{retained}, by decide⟩).asIdeal.absNorm = {p} := by",
            f"  rw [{prime_theorem}]",
            f"  rw [datum_primeIdeal_eq_certOfDatum {datum} ⟨{original}, by decide⟩]",
            "  exact primeOfCert_absNorm _",
            "",
        ])
        if exponent == 1:
            lines.extend([
                f"/-- Unit-power membership simplified explicitly with pow_one. -/",
                f"theorem {name}_mem : scaledRaw {a_name} {b_name} ∈ {datum}.primeIdeal.asIdeal := by",
                f"  simpa only [pow_one] using {name}_pow_mem",
                "",
            ])
    lines.extend(["end", f"end {ns}", ""])
    return "\n".join(lines).encode("utf-8")


def write_or_check(path: Path, payload: bytes, check: bool, dry_run: bool) -> None:
    if check:
        require(path.exists(), f"missing output {path}")
        require(path.read_bytes() == payload, f"output is not reproducible: {path}")
    elif not dry_run:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(payload)


def generate(root: Path, input_dir: Path, check: bool, dry_run: bool) -> dict[str, Any]:
    entries, rows, input_hashes = collect(root, input_dir)
    rendered: dict[Path, bytes] = {}
    chunk_records = []
    for start, stop in CHUNKS:
        selected = [item for item in entries if start <= item["row"] < stop]
        relative = CHUNK_DIR / f"Rows{start:03d}{stop:03d}.lean"
        payload = render_chunk(start, stop, selected, rows)
        rendered[relative] = payload
        chunk_records.append({
            "path": str(relative), "sha256": hashlib.sha256(payload).hexdigest(),
            "row_start": start, "row_stop": stop, "ordinary_count": len(selected),
            "namespace": namespace(start, stop),
        })
    aggregator_lines = [
        "-- Generated by scripts/non-scalar/generate_pilot_valuations.py; do not edit.",
        "-- Import all 252 generic ordinary RawKummer valuation certificates.",
        *(f"import NonScalar.GeneratedPilotValuations.Rows{start:03d}{stop:03d}" for start, stop in CHUNKS),
        "",
    ]
    rendered[OUTPUT] = "\n".join(aggregator_lines).encode("utf-8")

    manifest_entries = []
    for item in entries:
        name = stem(item)
        ns = namespace(next(start for start, stop in CHUNKS if start <= item["row"] < stop),
                       next(stop for start, stop in CHUNKS if start <= item["row"] < stop))
        record = dict(item)
        record.update({
            "datum_name": f"Elkies28.{item['module']}.{item['name']}",
            "multiplicity_theorem": f"{ns}.{name}_multiplicity",
            "pow_dvd_theorem": f"{ns}.{name}_pow_dvd",
            "pow_mem_theorem": f"{ns}.{name}_pow_mem",
            "retained_absNorm_theorem": f"{ns}.{name}_retained_absNorm",
            "mem_theorem": f"{ns}.{name}_mem" if item["exponent"] == 1 else None,
        })
        manifest_entries.append(record)
    manifest = {
        "schema": "elkies28-generic-pilot-valuations-v1",
        "generator": {"path": str(GENERATOR), "sha256": sha256_file(root / GENERATOR)},
        "row_range": {"start": 0, "stop": 20},
        "ordinary_count": 252,
        "exponent_counts": {"1": 251, "2": 1},
        "actual_coefficients": [rows[row] for row in range(20)],
        "normalization": {
            "s": "a*C1-b*K",
            "scaledRaw": "scaledRaw a b with the actual b from RelationInput, not forced to one",
            "rawLinearNorm": "s^3 + A*s*b^2 + C*b^3",
            "source_identity": "scaled_norm * RelationInput.norm_denominator = RelationInput.norm_numerator * C1^3",
            "raw_polynomial_crosscheck": "scaled_norm = C1^2 * (C1*a^3-C2*a^2*b+C3*a*b^2-C4*b^3)",
            "valuation": "exact Python p-adic valuation must equal independently parsed signed CSR exponent",
        },
        "non_unit_exponents": [
            {"row": item["row"], "original": item["original"], "exponent": item["exponent"]}
            for item in entries if item["exponent"] != 1
        ],
        "chunks": chunk_records,
        "output": {"path": str(OUTPUT), "sha256": hashlib.sha256(rendered[OUTPUT]).hexdigest()},
        "input_sha256": input_hashes,
        "source_sha256": {
            str(path): sha256_file(root / path) for path in (
                Path("proof/RawKummer.lean"), Path("proof/NonScalar/PrimeBridge.lean"),
                Path("proof/NonScalar/RawArithmetic.lean"),
                Path("proof/NonScalar/GeneratedLookup/Pilot000020.lean"), PILOT_MANIFEST,
            )
        },
        "entries": manifest_entries,
        "validation": {
            "full_source_rows": NROWS,
            "full_original_columns": NCOLS,
            "full_signed_support": NKEEP,
            "full_ordinary_datums": 92928,
            "root_and_norm_audit": "checked independently by generator",
            "lean_compilation": "not run by generator; see module-specific direct-check logs",
        },
    }
    rendered[MANIFEST] = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")
    for relative, payload in rendered.items():
        write_or_check(root / relative, payload, check, dry_run)
    return {"entries": len(entries), "chunks": len(CHUNKS), "outputs": len(rendered)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--input", type=Path, default=INPUT)
    parser.add_argument("--check", action="store_true", help="audit inputs and require byte-identical existing outputs")
    parser.add_argument("--dry-run", action="store_true", help="audit inputs and render without writing")
    args = parser.parse_args()
    require(not (args.check and args.dry_run), "--check and --dry-run are mutually exclusive")
    root = args.root.resolve()
    input_dir = args.input if args.input.is_absolute() else root / args.input
    try:
        result = generate(root, input_dir, args.check, args.dry_run)
    except (GenerationError, OSError, UnicodeError, ValueError, KeyError, json.JSONDecodeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    print(f"audited {NROWS} rows and 92928 ordinary Datums; generated {result['entries']} ordinary valuations "
          f"(251 exponent one, one exponent two) in {result['chunks']} chunks")
    if args.check:
        print("check passed: all generated outputs are reproducible")
    elif args.dry_run:
        print("dry-run passed: no files written")
    else:
        print(f"wrote {result['outputs']} generated outputs; Lean compilation not run by generator")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
