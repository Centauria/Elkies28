#!/usr/bin/env python3
"""Generate independent ordinary-prime lookup certificates from pinned data.

The retained-coordinate map is recomputed from every nonzero signed CSR entry.
Raw-tree paths and Datum/special-column assignments are read from the Lean sources,
rather than from another generator's intermediate files.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from dataclasses import dataclass
from pathlib import Path
import re
import sys
import tempfile
from typing import Iterable


EXPECTED_INPUT_SHA256 = {
    "Columns.txt": "e3579c2ac6db3a8a5259958df7ce59e01fb4b805182a79aa69175a52033e32eb",
    "RelationInteger.csr": "c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1",
}
EXPECTED_ROWS = 149155
EXPECTED_ORIGINALS = 92945
EXPECTED_RETAINED = 92638
ROOT = Path(__file__).resolve().parents[2]
INPUT_DIR = Path(".scratch/non-scalar-pilot/input")
GENERATED_DIR = Path("proof/NonScalar/GeneratedLookup")
GENERATOR_PATH = Path("scripts/non-scalar/generate_lookup.py")


class GenerationError(RuntimeError):
    pass


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def verify_inputs(root: Path) -> dict[str, dict[str, str]]:
    result: dict[str, dict[str, str]] = {}
    for name, expected in EXPECTED_INPUT_SHA256.items():
        path = root / INPUT_DIR / name
        actual = sha256_file(path)
        if actual != expected:
            raise GenerationError(
                f"SHA256 mismatch for {path}: expected {expected}, got {actual}"
            )
        result[name] = {"expected": expected, "actual": actual}
    return result


@dataclass(frozen=True)
class ColumnLabel:
    original: int
    rational_prime: int
    label: str
    raw_root: int | None

    @property
    def ordinary(self) -> bool:
        return self.raw_root is not None


def load_columns(root: Path) -> list[ColumnLabel]:
    path = root / INPUT_DIR / "Columns.txt"
    columns: list[ColumnLabel] = []
    with path.open(encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, 1):
            fields = line.split()
            if len(fields) != 3:
                raise GenerationError(f"{path}:{line_number}: expected three fields")
            try:
                original = int(fields[0])
                rational_prime = int(fields[1])
            except ValueError as exc:
                raise GenerationError(f"{path}:{line_number}: invalid integer") from exc
            if original != len(columns):
                raise GenerationError(
                    f"{path}:{line_number}: expected original {len(columns)}, got {original}"
                )
            label = fields[2]
            match = re.fullmatch(r"r([0-9]+)", label)
            raw_root = int(match.group(1)) if match else None
            columns.append(ColumnLabel(original, rational_prime, label, raw_root))
    if len(columns) != EXPECTED_ORIGINALS:
        raise GenerationError(
            f"expected {EXPECTED_ORIGINALS} columns, found {len(columns)}"
        )
    return columns


@dataclass(frozen=True)
class CsrData:
    row_entries: tuple[tuple[int, int], ...]
    keep: tuple[int, ...]
    keep_sha256: str
    nonzero_entries: int


def load_csr_and_keep(root: Path, wanted_row: int) -> CsrData:
    if not 0 <= wanted_row < EXPECTED_ROWS:
        raise GenerationError(f"row must be in [0, {EXPECTED_ROWS}), got {wanted_row}")
    path = root / INPUT_DIR / "RelationInteger.csr"
    support = bytearray(EXPECTED_ORIGINALS)
    row_entries: list[tuple[int, int]] = []
    nonzero_entries = 0
    with path.open(encoding="utf-8") as handle:
        header = handle.readline().split()
        expected_header = ["#", "rows", str(EXPECTED_ROWS), "columns", str(EXPECTED_ORIGINALS)]
        if header != expected_header:
            raise GenerationError(f"unexpected CSR header in {path}: {header!r}")
        for row in range(EXPECTED_ROWS):
            line = handle.readline()
            if not line:
                raise GenerationError(f"CSR ended before row {row}")
            fields = line.split()
            previous = -1
            for token in fields:
                try:
                    column_text, exponent_text = token.split(":", 1)
                    original = int(column_text)
                    exponent = int(exponent_text)
                except ValueError as exc:
                    raise GenerationError(f"invalid CSR token {token!r} at row {row}") from exc
                if not 0 <= original < EXPECTED_ORIGINALS:
                    raise GenerationError(f"out-of-range CSR column at row {row}: {original}")
                if original <= previous:
                    raise GenerationError(f"non-increasing CSR columns at row {row}")
                previous = original
                if exponent != 0:
                    support[original] = 1
                    nonzero_entries += 1
                    if row == wanted_row:
                        row_entries.append((original, exponent))
        if handle.read(1):
            raise GenerationError("CSR contains data after the declared row count")
    keep = tuple(original for original, present in enumerate(support) if present)
    if len(keep) != EXPECTED_RETAINED:
        raise GenerationError(
            f"expected {EXPECTED_RETAINED} retained columns, found {len(keep)}"
        )
    keep_digest = hashlib.sha256()
    for retained, original in enumerate(keep):
        keep_digest.update(f"{retained} {original}\n".encode("ascii"))
    return CsrData(tuple(row_entries), keep, keep_digest.hexdigest(), nonzero_entries)


@dataclass(frozen=True)
class RawEntry:
    expression: str
    datum_module: str | None
    datum_name: str | None


@dataclass(frozen=True)
class RawNode:
    module: str
    path: Path
    start: int
    length: int
    children: tuple[str, ...]
    entries: tuple[RawEntry, ...]


@dataclass(frozen=True)
class Datum:
    module: str
    name: str
    original: int
    rational_prime: int
    raw_root: int | None
    translated_root: int | None


@dataclass(frozen=True)
class TreeStep:
    parent: str
    child: str
    child_index: int
    child_count: int
    parent_start: int
    parent_length: int


@dataclass(frozen=True)
class Location:
    original: int
    retained: int
    exponent: int | None
    label: ColumnLabel
    datum: Datum
    block: RawNode
    block_offset: int
    steps: tuple[TreeStep, ...]


class LeanSources:
    """Lazy, hash-recording parser for the actual raw tree and Datum modules."""

    def __init__(self, root: Path):
        self.root = root
        self.texts: dict[Path, str] = {}
        self.hashes: dict[Path, str] = {}
        self.nodes: dict[str, RawNode] = {}
        self.data: dict[tuple[str, str], Datum] = {}

    def text(self, relative: Path) -> str:
        if relative not in self.texts:
            data = (self.root / relative).read_bytes()
            self.hashes[relative] = sha256_bytes(data)
            self.texts[relative] = data.decode("utf-8")
        return self.texts[relative]

    @staticmethod
    def module_path(module: str) -> Path:
        if re.fullmatch(r"K28(?:T00|T01|T02)N[0-9]{3}", module):
            return Path("proof/combinetree") / f"{module}.lean"
        if re.fullmatch(r"K28C[0-9]{3}", module):
            return Path("proof/raw") / f"{module}.lean"
        if re.fullmatch(r"K28[RQZ][0-9]{3}", module):
            return Path("proof/roots") / f"{module}.lean"
        if module == "K28Special":
            return Path("proof/K28Special.lean")
        raise GenerationError(f"unsupported raw-tree module name: {module}")

    def node(self, module: str) -> RawNode:
        if module in self.nodes:
            return self.nodes[module]
        relative = self.module_path(module)
        text = self.text(relative)
        range_match = re.search(
            r"theorem\s+rawData_rawColumns\s*:\s*rawData\.map\s+Column\.rawColumn\s*="
            r"\s*List\.range'\s+([0-9]+)\s+([0-9]+)",
            text,
        )
        length_match = re.search(
            r"theorem\s+rawData_length\s*:\s*rawData\.length\s*=\s*([0-9]+)", text
        )
        if not range_match or not length_match:
            raise GenerationError(f"missing rawData range/length theorem in {relative}")
        start, length = map(int, range_match.groups())
        if int(length_match.group(1)) != length:
            raise GenerationError(f"rawData length/range mismatch in {relative}")

        children: tuple[str, ...] = ()
        entries: tuple[RawEntry, ...] = ()
        if module.startswith("K28C"):
            body_match = re.search(
                r"(?ms)^def\s+rawData\s*:\s*List\s+Column\s*:=\s*\[\s*\n(.*?)^\s*\]\s*$",
                text,
            )
            if not body_match:
                raise GenerationError(f"cannot parse rawData list in {relative}")
            parsed_entries: list[RawEntry] = []
            for line in body_match.group(1).splitlines():
                expression = line.strip()
                if not expression:
                    continue
                if not expression.endswith(","):
                    raise GenerationError(f"unterminated rawData entry in {relative}: {line}")
                expression = expression[:-1].strip()
                datum_match = re.fullmatch(
                    r"Elkies28\.K28Column\.ofDatum\s+Elkies28\.(K28[RQZ][0-9]{3})\.(datum[0-9]+)",
                    expression,
                )
                special_match = re.fullmatch(
                    r"Elkies28\.(K28Special)\.(column[0-9]{3})", expression
                )
                if datum_match:
                    datum_module, datum_name = datum_match.groups()
                elif special_match:
                    datum_module, datum_name = special_match.groups()
                else:
                    datum_module, datum_name = None, None
                parsed_entries.append(RawEntry(expression, datum_module, datum_name))
            entries = tuple(parsed_entries)
            if len(entries) != length:
                raise GenerationError(
                    f"rawData entry count mismatch in {relative}: {len(entries)} != {length}"
                )
        else:
            body_match = re.search(
                r"(?ms)^noncomputable\s+def\s+rawData\s*:\s*List\s+Column\s*:=\s*\n(.*?)^\s*\[\]\s*$",
                text,
            )
            if not body_match:
                raise GenerationError(f"cannot parse rawData append tree in {relative}")
            children = tuple(
                re.findall(
                    r"Elkies28\.(K28(?:T[0-9]+N[0-9]+|C[0-9]+))\.rawData",
                    body_match.group(1),
                )
            )
            if not children:
                raise GenerationError(f"no rawData children found in {relative}")
        result = RawNode(module, relative, start, length, children, entries)
        self.nodes[module] = result
        return result

    def datum(self, module: str, name: str) -> Datum:
        key = (module, name)
        if key in self.data:
            return self.data[key]
        relative = self.module_path(module)
        text = self.text(relative)
        if module == "K28Special":
            pattern = re.compile(
                r"(?m)^noncomputable\s+def\s+" + re.escape(name)
                + r"\s*:\s*Column\s*:=\s*\n?\s*"
                r"(?:ofPrime|thetaColumn|qColumn)\s+([0-9]+)\s+([0-9]+)\b"
            )
            matches = pattern.findall(text)
            if len(matches) != 1:
                raise GenerationError(
                    f"expected one {module}.{name} definition, found {len(matches)}"
                )
            original, rational_prime = map(int, matches[0])
            result = Datum(module, name, original, rational_prime, None, None)
            self.data[key] = result
            return result
        pattern = re.compile(
            r"(?m)^def\s+" + re.escape(name) + r"\s*:\s*Datum\s*:=\s*\n"
            r"\s*⟨\s*([0-9]+),\s*([0-9]+),\s*([0-9]+),\s*([0-9]+),"
        )
        matches = pattern.findall(text)
        if len(matches) != 1:
            raise GenerationError(f"expected one {module}.{name} definition, found {len(matches)}")
        original, rational_prime, raw_root, translated_root = map(int, matches[0])
        result = Datum(module, name, original, rational_prime, raw_root, translated_root)
        self.data[key] = result
        return result

    def presentation_root(self) -> str:
        relative = Path("proof/K28OrdinaryPresentation.lean")
        text = self.text(relative)
        match = re.search(
            r"noncomputable\s+def\s+rawData\s*:\s*List\s+Column\s*:=\s*"
            r"Elkies28\.(K28T02N[0-9]{3})\.rawData",
            text,
        )
        if not match:
            raise GenerationError(f"cannot identify presentation rawData root in {relative}")
        return match.group(1)

    def locate(
        self,
        original: int,
        retained: int,
        exponent: int | None,
        label: ColumnLabel,
        root_module: str,
    ) -> Location:
        node = self.node(root_module)
        if (node.start, node.length) != (0, EXPECTED_ORIGINALS):
            raise GenerationError(f"unexpected full rawData range in {node.path}")
        steps: list[TreeStep] = []
        while node.children:
            children = [self.node(child) for child in node.children]
            expected_start = node.start
            for child in children:
                if child.start != expected_start:
                    raise GenerationError(
                        f"non-contiguous rawData children in {node.path}: "
                        f"expected {expected_start}, got {child.start} for {child.module}"
                    )
                expected_start += child.length
            if expected_start != node.start + node.length:
                raise GenerationError(f"child lengths do not cover {node.path}")
            matches = [
                index
                for index, child in enumerate(children)
                if child.start <= original < child.start + child.length
            ]
            if len(matches) != 1:
                raise GenerationError(f"original {original} is not uniquely located in {node.path}")
            index = matches[0]
            child = children[index]
            steps.append(
                TreeStep(node.module, child.module, index, len(children), node.start, node.length)
            )
            node = child
        if not node.module.startswith("K28C"):
            raise GenerationError(f"raw-tree path for {original} did not end in a K28C block")
        offset = original - node.start
        if not 0 <= offset < len(node.entries):
            raise GenerationError(f"invalid block offset for original {original} in {node.path}")
        entry = node.entries[offset]
        if entry.datum_module is None or entry.datum_name is None:
            raise GenerationError(f"original {original} is not a Datum or special raw entry")
        datum = self.datum(entry.datum_module, entry.datum_name)
        expected = (original, label.rational_prime, label.raw_root)
        actual = (datum.original, datum.rational_prime, datum.raw_root)
        if actual != expected:
            raise GenerationError(
                f"Datum/Columns mismatch for original {original}: {actual} != {expected}"
            )
        return Location(original, retained, exponent, label, datum, node, offset, tuple(steps))


def append_membership_path(index: int, count: int, leaf: str) -> str:
    """Membership in left-associated child₀ ++ … ++ childₙ₋₁ ++ []."""
    if count < 1 or not 0 <= index < count:
        raise GenerationError(f"invalid append path child {index} of {count}")
    if index == 0:
        result = leaf
        wrappers = count
    else:
        result = f"Or.inr ({leaf})"
        wrappers = count - index
    for _ in range(wrappers):
        result = f"Or.inl ({result})"
    return result


def theorem_stem(original: int) -> str:
    return f"{original:05d}"


def render_lean(
    row: int | None, locations: Iterable[Location]
) -> tuple[str, list[dict[str, object]]]:
    special = row is None
    namespace = (
        "Elkies28.NonScalar.GeneratedLookup.SpecialRows"
        if special
        else f"Elkies28.NonScalar.GeneratedLookup.Row{row:05d}"
    )
    description = (
        "-- Special raw columns 0 through 14; coordinates are zero-based."
        if special
        else f"-- Ordinary columns in signed CSR row {row}; coordinates are zero-based."
    )
    lines = [
        "-- Generated independently by scripts/non-scalar/generate_lookup.py; do not edit.",
        description,
        "import K28RawPrimeLookupFinal",
        "",
        f"namespace {namespace}",
        "",
        "noncomputable section",
        "",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 10000000",
        "",
    ]
    manifest_entries: list[dict[str, object]] = []
    for location in locations:
        stem = theorem_stem(location.original)
        target = f"Elkies28.{location.datum.module}.{location.datum.name}"
        is_datum = location.datum.raw_root is not None
        column = f"Elkies28.K28Column.ofDatum {target}" if is_datum else target
        prime_target = f"{target}.primeIdeal" if is_datum else f"{target}.prime"
        keep_name = f"keep_{stem}"
        prime_name = f"ordinaryPrime_{stem}"
        exponent_doc = (
            "special raw column"
            if location.exponent is None
            else f"CSR exponent {location.exponent}"
        )
        raw_root_doc = location.datum.raw_root if is_datum else "special"
        lines.extend(
            [
                f"/-- Retained {location.retained} maps to original {location.original}; "
                f"{exponent_doc}. -/",
                f"theorem {keep_name} : FullData.keep ⟨{location.retained}, by decide⟩ = "
                f"⟨{location.original}, by decide⟩ := by",
                "  decide +kernel",
                "",
                f"/-- Original {location.original}: p = {location.label.rational_prime}, "
                f"raw root = {raw_root_doc}, raw block offset {location.block_offset}. -/",
                f"theorem {prime_name} :",
                f"    K28OrdinaryPresentation.ordinaryPrime ⟨{location.retained}, by decide⟩ =",
                f"      {prime_target} := by",
                f"  have hc : {column} ∈ Elkies28.{location.block.module}.rawData := by",
                "    apply List.mem_iff_getElem.mpr",
                f"    exact ⟨{location.block_offset}, by decide, rfl⟩",
            ]
        )
        previous = "hc"
        reversed_steps = list(reversed(location.steps))
        for depth, step in enumerate(reversed_steps):
            current = f"h{depth}"
            is_root = depth == len(reversed_steps) - 1
            target = (
                "Elkies28.K28OrdinaryPresentation.rawData"
                if is_root
                else f"Elkies28.{step.parent}.rawData"
            )
            lines.append(f"  have {current} : {column} ∈ {target} := by")
            if is_root:
                lines.append(f"    change {column} ∈ Elkies28.{step.parent}.rawData")
            lines.extend(
                [
                    f"    rw [Elkies28.{step.parent}.rawData]",
                    "    simp only [List.mem_append]",
                    f"    exact {append_membership_path(step.child_index, step.child_count, previous)}",
                ]
            )
            previous = current
        lines.extend(
            [
                "  change K28OrdinaryPresentation.rawPrime "
                f"(FullData.keep ⟨{location.retained}, by decide⟩) =",
                f"    {prime_target}",
                f"  rw [{keep_name}]",
                "  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem "
                f"{previous} ⟨{location.original}, by decide⟩ (by decide)",
                "",
            ]
        )
        manifest_entries.append(
            {
                "original": location.original,
                "retained": location.retained,
                "exponent": location.exponent,
                "column": {
                    "rational_prime": location.label.rational_prime,
                    "label": location.label.label,
                    "raw_root": location.label.raw_root,
                },
                ("datum" if is_datum else "special_column"): {
                    "module": location.datum.module,
                    "name": location.datum.name,
                    "raw_column": location.datum.original,
                    "rational_prime": location.datum.rational_prime,
                    "raw_root": location.datum.raw_root,
                    "translated_root": location.datum.translated_root,
                },
                "raw_block": {
                    "module": location.block.module,
                    "start": location.block.start,
                    "length": location.block.length,
                    "offset": location.block_offset,
                },
                "tree_path": [
                    {
                        "parent": step.parent,
                        "child": step.child,
                        "child_index": step.child_index,
                        "child_count": step.child_count,
                        "parent_start": step.parent_start,
                        "parent_length": step.parent_length,
                    }
                    for step in location.steps
                ],
                "keep_theorem": f"{namespace}.{keep_name}",
                "ordinary_prime_theorem": f"{namespace}.{prime_name}",
            }
        )
    lines.extend(["end", f"end {namespace}", ""])
    return "\n".join(lines), manifest_entries


def relative_output(root: Path, value: str | Path) -> Path:
    path = Path(value)
    return path if not path.is_absolute() else path.resolve().relative_to(root.resolve())


def write_or_check(path: Path, data: bytes, check: bool, dry_run: bool) -> None:
    if dry_run:
        return
    if check:
        if not path.is_file():
            raise GenerationError(f"check failed: missing {path}")
        if path.read_bytes() != data:
            raise GenerationError(f"check failed: generated content differs at {path}")
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_file() and path.read_bytes() == data:
        return
    descriptor, temporary_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    try:
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(data)
        os.replace(temporary_name, path)
    except BaseException:
        try:
            os.unlink(temporary_name)
        except FileNotFoundError:
            pass
        raise


def generate(args: argparse.Namespace) -> dict[str, object]:
    root = args.root.resolve()
    input_hashes = verify_inputs(root)
    columns = load_columns(root)
    csr = load_csr_and_keep(root, args.row)
    retained_by_original = {original: retained for retained, original in enumerate(csr.keep)}

    ordinary: list[tuple[int, int | None]]
    if args.special:
        if args.column is not None:
            raise GenerationError("--column cannot be combined with --special")
        special_originals = list(range(15))
        missing = [original for original in special_originals if original not in retained_by_original]
        if missing:
            raise GenerationError(f"special columns are not retained: {missing}")
        non_special = [original for original in special_originals if columns[original].ordinary]
        if non_special:
            raise GenerationError(f"unexpected ordinary labels in special columns: {non_special}")
        ordinary = [(original, None) for original in special_originals]
    else:
        ordinary = [
            (original, exponent)
            for original, exponent in csr.row_entries
            if columns[original].ordinary
        ]
        if args.column is not None:
            selected = set(args.column)
            if len(selected) != len(args.column):
                raise GenerationError("duplicate --column arguments")
            available = {original for original, _ in ordinary}
            missing = sorted(selected - available)
            if missing:
                raise GenerationError(
                    f"requested columns are not nonzero ordinary entries in row {args.row}: {missing}"
                )
            ordinary = [entry for entry in ordinary if entry[0] in selected]

    sources = LeanSources(root)
    root_module = sources.presentation_root()
    locations = [
        sources.locate(
            original,
            retained_by_original[original],
            exponent,
            columns[original],
            root_module,
        )
        for original, exponent in ordinary
    ]
    lean_text, entries = render_lean(None if args.special else args.row, locations)
    lean_bytes = lean_text.encode("utf-8")

    default_stem = "SpecialRows" if args.special else f"Row{args.row:05d}"
    output_relative = relative_output(
        root, args.output or GENERATED_DIR / f"{default_stem}.lean"
    )
    manifest_relative = relative_output(
        root, args.manifest or GENERATED_DIR / f"{default_stem}.manifest.json"
    )
    for relative in (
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
    generator_hash = sha256_file(root / GENERATOR_PATH)
    manifest = {
        "schema": "elkies28-independent-lookup-v1",
        "generator": {"path": str(GENERATOR_PATH), "sha256": generator_hash},
        "input_sha256": input_hashes,
        "retained_columns": {
            "method": "ascending union of nonzero columns over all signed CSR rows",
            "coordinate_convention": "zero-based original and retained Fin values",
            "count": len(csr.keep),
            "mapping_sha256": csr.keep_sha256,
            "mapping_format": "one 'retained original' decimal pair and newline per entry",
            "nonzero_csr_entries": csr.nonzero_entries,
        },
        "row": None
        if args.special
        else {
            "index": args.row,
            "nonzero_entry_count": len(csr.row_entries),
            "ordinary_entry_count": len(entries),
        },
        "output": {"path": str(output_relative), "sha256": sha256_bytes(lean_bytes)},
        "entries": entries,
        "source_sha256": {
            str(path): sources.hashes[path] for path in sorted(sources.hashes, key=str)
        },
        "validation": {
            "input_hashes": "verified",
            "retention_and_raw_tree": "checked_by_generator",
            "lean_compilation": "not_run_by_generator",
        },
    }
    if args.special:
        manifest["special_columns"] = {
            "originals": list(range(15)),
            "entry_count": len(entries),
            "target": "K28Special.columnNNN.prime with explicit rawData membership",
        }
    manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")
    write_or_check(root / output_relative, lean_bytes, args.check, args.dry_run)
    write_or_check(root / manifest_relative, manifest_bytes, args.check, args.dry_run)
    return {
        "output": output_relative,
        "manifest": manifest_relative,
        "output_sha256": sha256_bytes(lean_bytes),
        "manifest_sha256": sha256_bytes(manifest_bytes),
        "retained": len(csr.keep),
        "ordinary": len(entries),
        "row_nonzero": len(csr.row_entries),
        "source_count": len(sources.hashes),
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root")
    parser.add_argument("--row", type=int, default=16, help="zero-based signed CSR row")
    parser.add_argument(
        "--special",
        action="store_true",
        help="generate certificates for retained special raw columns 0 through 14",
    )
    parser.add_argument(
        "--column",
        type=int,
        action="append",
        help="zero-based original ordinary column; repeat to select a subset",
    )
    parser.add_argument("--output", type=Path, help="generated Lean path (relative to root)")
    parser.add_argument("--manifest", type=Path, help="manifest path (relative to root)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="verify outputs without writing")
    mode.add_argument("--dry-run", action="store_true", help="parse and validate without writing")
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    try:
        result = generate(args)
    except (GenerationError, OSError, UnicodeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    if args.special:
        print(
            f"special raw columns 0..14: {result['ordinary']} certificates; "
            f"retained={result['retained']}; sources={result['source_count']}"
        )
    else:
        print(
            f"row {args.row}: {result['row_nonzero']} nonzero entries, "
            f"{result['ordinary']} ordinary certificates; retained={result['retained']}; "
            f"sources={result['source_count']}"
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
