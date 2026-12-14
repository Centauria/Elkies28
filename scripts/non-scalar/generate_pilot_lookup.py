#!/usr/bin/env python3
"""Generate complete signed-row lookup certificates from packed FullData.

The pilot uses the actual packed FullData Rows/Columns payloads as its source of
retained coordinates and original-column identities.  The pinned CSR is parsed
independently and is only a cross-check, never a source of retained indices.
Raw-tree paths and prime targets are delegated to the independent Datum parser;
no prime list, prime distinctness, or row ordering is assumed.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
from typing import Iterable


ROOT = Path(__file__).resolve().parents[2]
GENERATOR_PATH = Path("scripts/non-scalar/generate_pilot_lookup.py")
BASE_GENERATOR_PATH = Path("scripts/non-scalar/generate_lookup.py")
DEFAULT_PAYLOAD_ROOT = Path("proof/NonScalar/Generated")
BASE_SPEC = importlib.util.spec_from_file_location(
    "elkies28_independent_lookup_base", ROOT / BASE_GENERATOR_PATH
)
if BASE_SPEC is None or BASE_SPEC.loader is None:
    raise ImportError(f"cannot load {ROOT / BASE_GENERATOR_PATH}")
base = importlib.util.module_from_spec(BASE_SPEC)
sys.modules[BASE_SPEC.name] = base
BASE_SPEC.loader.exec_module(base)


class GenerationError(base.GenerationError):
    pass


def read_nat_block(text: str, label: str, block: int) -> list[int]:
    """Read one of the actual ``Vector Nat 128`` packed payload blocks."""
    name = f"{label}Block{block:04d}"
    match = re.search(
        rf"(?ms)^def {name} : Vector Nat 128 := ⟨#\[\s*\n(.*?)^\], by decide(?: \+kernel)?⟩",
        text,
    )
    if not match:
        raise GenerationError(f"missing or malformed packed block {name}")
    values = [int(value, 16) for value in re.findall(r"0x([0-9a-f]+),", match.group(1))]
    if len(values) != 128:
        raise GenerationError(f"{name}: found {len(values)} entries instead of 128")
    return values


class PackedPayload:
    """Independent decoder plus hash recorder for the actual FullData payload."""

    def __init__(self, root: Path):
        self.root = root
        self.hashes: dict[Path, str] = {}
        self.columns: list[tuple[int, int, str, int | None]] | None = None

    def module_path(self, name: str) -> Path:
        relative = self.root / f"{name}.lean"
        data = (base.ROOT / relative).read_bytes()
        self.hashes[relative] = base.sha256_bytes(data)
        return relative

    def row(self, row: int) -> list[tuple[int, int]]:
        if not 0 <= row < base.EXPECTED_ROWS:
            raise GenerationError(f"row outside packed FullData: {row}")
        relative = self.module_path(f"Rows{row // 2048:03d}")
        text = (base.ROOT / relative).read_text(encoding="utf-8", errors="strict")
        code = read_nat_block(text, "rows", row // 128)[row % 128]
        entries: list[tuple[int, int]] = []
        word_base = base.EXPECTED_RETAINED * 32
        previous = -1
        for _ in range(64):
            if code == 0:
                break
            code, word = divmod(code, word_base)
            retained = word % base.EXPECTED_RETAINED
            encoded = word // base.EXPECTED_RETAINED
            if not 1 <= encoded < 32:
                raise GenerationError(f"{relative}: invalid zigzag exponent {encoded}")
            if retained <= previous:
                raise GenerationError(f"{relative}: retained coordinates are not increasing")
            exponent = encoded // 2 if encoded % 2 == 0 else -((encoded + 1) // 2)
            if exponent == 0:
                raise GenerationError(f"{relative}: zero exponent in nonzero sparse row")
            entries.append((retained, exponent))
            previous = retained
        if code != 0:
            raise GenerationError(f"{relative}: row exceeds the 64-word decode fuel")
        return entries

    def load_columns(self) -> list[ColumnWithKey]:
        if self.columns is not None:
            return self.columns
        columns: list[ColumnWithKey] = []
        for group in range((base.EXPECTED_RETAINED + 2047) // 2048):
            relative = self.module_path(f"Columns{group:03d}")
            text = (base.ROOT / relative).read_text(encoding="utf-8", errors="strict")
            codes: list[int] = []
            for local_block in range(16):
                block = 16 * group + local_block
                if 128 * block >= base.EXPECTED_RETAINED:
                    break
                codes.extend(read_nat_block(text, "columns", block))
            count = min(2048, base.EXPECTED_RETAINED - 2048 * group)
            codes = codes[:count]
            start = 2048 * group
            for retained, code in enumerate(codes, start):
                original = code % base.EXPECTED_ORIGINALS
                code //= base.EXPECTED_ORIGINALS
                rational_prime = code % (1 << 21)
                tag = code // (1 << 21)
                raw, kind = divmod(tag, 2)
                if kind == 0:
                    key: int | None = raw
                    label = f"r{key}"
                elif kind == 1:
                    key = None
                    label = f"j{raw}"
                else:
                    raise GenerationError(f"{relative}: invalid special-column tag {tag}")
                columns.append(ColumnWithKey(
                    retained, original, rational_prime, label, key
                ))
        if len(columns) != base.EXPECTED_RETAINED:
            raise GenerationError("packed retained-column count mismatch")
        originals = [column.original for column in columns]
        if originals != sorted(originals) or len(set(originals)) != len(originals):
            raise GenerationError("packed original columns are not strictly increasing")
        self.columns = columns
        return columns


from dataclasses import dataclass


@dataclass(frozen=True)
class ColumnWithKey:
    retained: int
    original: int
    rational_prime: int
    label: str
    raw_root: int | None

    @property
    def ordinary(self) -> bool:
        return self.raw_root is not None


def load_csr_rows(
    root: Path, start: int, stop: int
) -> tuple[dict[int, tuple[tuple[int, int], ...]], base.CsrData]:
    """One independent pass over pinned CSR, retaining only the requested rows."""
    path = root / base.INPUT_DIR / "RelationInteger.csr"
    support = bytearray(base.EXPECTED_ORIGINALS)
    rows: dict[int, list[tuple[int, int]]] = {row: [] for row in range(start, stop)}
    nonzero_entries = 0
    with path.open(encoding="utf-8") as handle:
        header = handle.readline().split()
        expected = ["#", "rows", str(base.EXPECTED_ROWS), "columns", str(base.EXPECTED_ORIGINALS)]
        if header != expected:
            raise GenerationError(f"unexpected CSR header in {path}: {header!r}")
        for row in range(base.EXPECTED_ROWS):
            line = handle.readline()
            if not line:
                raise GenerationError(f"CSR ended before row {row}")
            previous = -1
            for token in line.split():
                try:
                    column_text, exponent_text = token.split(":", 1)
                    original, exponent = int(column_text), int(exponent_text)
                except ValueError as exc:
                    raise GenerationError(f"invalid CSR token {token!r} at row {row}") from exc
                if not 0 <= original < base.EXPECTED_ORIGINALS or original <= previous:
                    raise GenerationError(f"invalid or non-increasing CSR column at row {row}")
                previous = original
                if exponent != 0:
                    support[original] = 1
                    nonzero_entries += 1
                    if row in rows:
                        rows[row].append((original, exponent))
        if handle.read(1):
            raise GenerationError("CSR contains data after the declared row count")
    keep = tuple(original for original, present in enumerate(support) if present)
    if len(keep) != base.EXPECTED_RETAINED:
        raise GenerationError(f"expected {base.EXPECTED_RETAINED} retained columns, found {len(keep)}")
    keep_digest = hashlib.sha256()
    for retained, original in enumerate(keep):
        keep_digest.update(f"{retained} {original}\n".encode("ascii"))
    frozen = {row: tuple(entries) for row, entries in rows.items()}
    return frozen, base.CsrData((), keep, keep_digest.hexdigest(), nonzero_entries)


def parse_range(value: str) -> tuple[int, int]:
    match = re.fullmatch(r"([0-9]+):([0-9]+)", value)
    if not match:
        raise argparse.ArgumentTypeError("expected START:STOP with decimal row indices")
    start, stop = map(int, match.groups())
    if not 0 <= start < stop <= base.EXPECTED_ROWS:
        raise argparse.ArgumentTypeError(
            f"require 0 <= START < STOP <= {base.EXPECTED_ROWS}"
        )
    return start, stop


def compare_sources(
    payload: PackedPayload,
    entries: list[tuple[int, int]],
    columns: list[ColumnWithKey],
    keep: tuple[int, ...],
    original_labels: list[base.ColumnLabel],
    csr_entries: dict[int, int],
    row: int,
) -> None:
    if tuple(column.original for column in columns) != keep:
        raise GenerationError(f"row {row}: packed FullData column payload differs from CSR keep map")
    payload_csr = {
        columns[retained].original: exponent for retained, exponent in entries
    }
    if payload_csr != csr_entries:
        raise GenerationError(f"row {row}: packed FullData row differs from pinned CSR")
    for retained, _ in entries:
        actual = columns[retained]
        expected = original_labels[actual.original]
        if (actual.rational_prime, actual.label) != (expected.rational_prime, expected.label):
            raise GenerationError(
                f"row {row}: packed key differs from Columns.txt at retained {retained}"
            )
    # Ordinary Datum identity, p, and root are checked again by LeanSources.locate.
    del original_labels


def sources_to_record(sources: base.LeanSources, payload: PackedPayload) -> dict[str, str]:
    payload.module_path("Payload")
    for relative in (
        BASE_GENERATOR_PATH,
        Path("scripts/non-scalar/pack_lean_data.py"),
        Path("proof/NonScalar/DataCodec.lean"),
        Path("proof/K28RawPrimeLookupFinal.lean"),
        Path("proof/K28RawDataLookupMember.lean"),
        Path("proof/K28OrdinaryPresentation.lean"),
        Path("proof/FullData/Matrix.lean"),
        Path("proof/FullData/Projection.lean"),
        Path("proof/FullData/ProjectionChecks.lean"),
        Path("proof/K28Column.lean"),
        Path("proof/K28RootDatum.lean"),
    ):
        sources.text(relative)
    hashes = dict(sources.hashes)
    hashes.update(payload.hashes)
    return {str(path): hashes[path] for path in sorted(hashes, key=str)}


def generate(args: argparse.Namespace) -> dict[str, object]:
    base.ROOT = args.root.resolve()
    input_hashes = base.verify_inputs(base.ROOT)
    original_labels = base.load_columns(base.ROOT)
    csr_rows, csr = load_csr_rows(base.ROOT, *args.pilot_range)
    retained_by_original = {
        original: retained for retained, original in enumerate(csr.keep)
    }
    payload_root = args.payload_root
    payload = PackedPayload(payload_root)
    packed_columns = payload.load_columns()
    if tuple(column.original for column in packed_columns) != csr.keep:
        raise GenerationError("packed FullData columns do not reproduce the pinned keep map")

    all_entries: list[base.Location] = []
    row_records: list[dict[str, object]] = []
    sources = base.LeanSources(base.ROOT)
    root_module = sources.presentation_root()
    for row in range(*args.pilot_range):
        packed_entries = payload.row(row)
        csr_entries = dict(csr_rows[row])
        compare_sources(
            payload, packed_entries, packed_columns, csr.keep,
            original_labels, csr_entries, row,
        )
        for retained, exponent in packed_entries:
            column = packed_columns[retained]
            label = original_labels[column.original]
            location = sources.locate(
                column.original, retained, exponent, label, root_module
            )
            if retained_by_original[location.original] != retained:
                raise GenerationError("internal original-to-retained reconciliation failed")
            all_entries.append(location)
        row_records.append({
            "index": row,
            "nonzero_entry_count": len(packed_entries),
            "ordinary_entry_count": len(packed_entries),
            "retained_coordinates": [retained for retained, _ in packed_entries],
        })

    start, stop = args.pilot_range
    namespace = f"Elkies28.NonScalar.GeneratedLookup.Pilot{start:03d}{stop:03d}"
    lines = [
        "-- Generated independently by scripts/non-scalar/generate_pilot_lookup.py; do not edit.",
        f"-- Complete signed rows {start} through {stop - 1}; all Fin values are zero-based.",
        "-- Coordinates and original identities come from the packed FullData payload.",
        "-- No prime-ideal injectivity or CSR-order distinctness is assumed.",
        "import K28RawPrimeLookupFinal",
        "",
        f"namespace {namespace}",
        "",
        "noncomputable section",
        "",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 10000000",
        "",
        "/-- One signed sparse-row choice in retained and original coordinates. -/",
        "structure SignedColumnChoice where",
        "  retainedColumn : Fin 92638",
        "  originalColumn : Fin 92945",
        "  exponent : ℤ",
        "",
    ]
    manifest_entries: list[dict[str, object]] = []
    cursor = 0
    for record in row_records:
        row = int(record["index"])
        count = int(record["nonzero_entry_count"])
        locations = all_entries[cursor:cursor + count]
        cursor += count
        lines.extend([
            f"/-- Every nonzero signed entry of genuine row {row}, in increasing retained order. -/",
            f"def row{row:05d}_column_choices : List SignedColumnChoice := [",
        ])
        for location in locations:
            lines.extend([
                f"  {{ retainedColumn := ⟨{location.retained}, by decide⟩",
                f"    originalColumn := ⟨{location.original}, by decide⟩",
                f"    exponent := ({location.exponent} : ℤ) }},",
            ])
        lines.extend(["  ]", ""])
        lean, entries = base.render_lean(row, locations)
        # Reuse only the theorem bodies, with theorem names qualified by row to
        # prevent collisions between rows sharing a retained coordinate.
        namespace_marker = f"namespace Elkies28.NonScalar.GeneratedLookup.Row{row:05d}"
        body = lean.split(namespace_marker, 1)[1]
        body = body.split("noncomputable section", 1)[1]
        body = body.split("set_option maxHeartbeats 10000000", 1)[1]
        body = body.rsplit("end\nend ", 1)[0]
        for location, entry in zip(locations, entries, strict=True):
            stem = base.theorem_stem(location.original)
            body = body.replace(f"keep_{stem}", f"row{row:05d}_keep_{location.retained:05d}")
            body = body.replace(
                f"ordinaryPrime_{stem}",
                f"row{row:05d}_ordinaryPrime_{location.retained:05d}",
            )
            entry["row"] = row
            entry["row_choices"] = f"{namespace}.row{row:05d}_column_choices"
            entry["keep_theorem"] = (
                f"{namespace}.row{row:05d}_keep_{location.retained:05d}"
            )
            entry["ordinary_prime_theorem"] = (
                f"{namespace}.row{row:05d}_ordinaryPrime_{location.retained:05d}"
            )
            manifest_entries.append(entry)
        lines.append(body.strip("\n"))
        lines.append("")
    if cursor != len(all_entries):
        raise GenerationError("internal row partition mismatch")
    lines.extend(["end", f"end {namespace}", ""])
    lean_bytes = "\n".join(lines).encode("utf-8")
    stem = f"Pilot{start:03d}{stop:03d}"
    output_relative = base.relative_output(
        base.ROOT, args.output or base.GENERATED_DIR / f"{stem}.lean"
    )
    manifest_relative = base.relative_output(
        base.ROOT, args.manifest or base.GENERATED_DIR / f"{stem}.manifest.json"
    )
    generator_hash = base.sha256_file(base.ROOT / GENERATOR_PATH)
    manifest = {
        "schema": "elkies28-independent-pilot-lookup-v1",
        "generator": {"path": str(GENERATOR_PATH), "sha256": generator_hash},
        "input_sha256": input_hashes,
        "payload": {
            "root": str(payload_root),
            "coordinate_source": "RowsNNN retained words decoded from actual FullData payload",
            "original_identity_source": "ColumnsNNN packed original/p/tag keys",
            "csr_role": "independent cross-check only; not used to choose retained indices",
        },
        "retained_columns": {
            "method": "packed Columns payload, independently checked against ascending union of all nonzero CSR columns",
            "count": len(csr.keep),
            "mapping_sha256": csr.keep_sha256,
            "mapping_format": "one 'retained original' decimal pair and newline per entry",
            "nonzero_csr_entries": csr.nonzero_entries,
        },
        "row_range": {"start": start, "stop": stop, "rows": row_records},
        "row_nonzero_counts": {
            str(record["index"]): record["nonzero_entry_count"] for record in row_records
        },
        "sparse_row_semantics": {
            "choices_type": "List SignedColumnChoice with retainedColumn, originalColumn, exponent",
            "complete_nonzero_rows": True,
            "prime_distinctness_assumed": False,
        },
        "output": {"path": str(output_relative), "sha256": base.sha256_bytes(lean_bytes)},
        "entries": manifest_entries,
        "source_sha256": sources_to_record(sources, payload),
        "validation": {
            "input_hashes": "verified",
            "payload_against_csr_and_columns": "checked_independently_for_every_entry",
            "retention_and_raw_tree": "checked_by_generator",
            "lean_compilation": "not_run_by_generator",
        },
    }
    manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")
    base.write_or_check(base.ROOT / output_relative, lean_bytes, args.check, args.dry_run)
    base.write_or_check(base.ROOT / manifest_relative, manifest_bytes, args.check, args.dry_run)
    return {
        "output": output_relative,
        "manifest": manifest_relative,
        "output_sha256": base.sha256_bytes(lean_bytes),
        "manifest_sha256": base.sha256_bytes(manifest_bytes),
        "retained": len(csr.keep),
        "rows": row_records,
        "certificates": len(all_entries),
        "sources": len(payload.hashes) + len(sources.hashes),
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--pilot-range", type=parse_range, default=(0, 20))
    parser.add_argument("--payload-root", type=Path, default=DEFAULT_PAYLOAD_ROOT)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--manifest", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--dry-run", action="store_true")
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    try:
        result = generate(args)
    except (base.GenerationError, OSError, UnicodeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    counts = {row["index"]: row["nonzero_entry_count"] for row in result["rows"]}
    print(
        f"rows {args.pilot_range[0]}:{args.pilot_range[1]} nonzero counts: {counts}; "
        f"certificates={result['certificates']}; retained={result['retained']}"
    )
    print(f"Lean: {result['output']} sha256={result['output_sha256']}")
    print(f"manifest: {result['manifest']} sha256={result['manifest_sha256']}")
    if args.check:
        print("check passed: outputs are reproducible")
    elif args.dry_run:
        print("dry-run passed: no files written; Lean compilation not run")
    else:
        print("generation complete; Lean compilation not run")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
