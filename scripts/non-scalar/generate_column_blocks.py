#!/usr/bin/env python3
"""Generate stable global retained-column certificate blocks.

The signed-support map is recomputed by streaming every one of the 149155 pinned
CSR rows.  Blocks depend only on that global map and the audited global Lean raw
column/Datum sources, never on a row shard.  Ordinary columns receive a reusable
RootCert, prime identity, and absolute-norm theorem.  All 17 special columns are
kept in a separate tagged module and are never passed to raw-root code.

No manifest is written below ``proof/``.  The deterministic machine-readable
plan and hash report lives in the private scratch directory (mode 0700).
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
import tempfile
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
GENERATOR = Path("scripts/non-scalar/generate_column_blocks.py")
BASE_GENERATOR = Path("scripts/non-scalar/generate_lookup.py")
REPLAY_GENERATOR = Path("scripts/non-scalar/replay_data.py")
INPUT_DIR = Path(".scratch/non-scalar-pilot/input")
OUTPUT_DIR = Path("proof/NonScalar/GeneratedColumns")
PRIVATE_DIR = Path(".scratch/non-scalar-columns")
ROWS, ORIGINALS, RETAINED = 149155, 92945, 92638
BLOCK_SIZE = 1000
C1 = 64023127168000
C2 = 10309553525987840512490787747
C3 = -3858878002265332645698861066081585182608
C4 = -69043295714402138353376748510210837676894689434302674
K = 3436517841995946837496929249
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
SMALL_SPECIALS = tuple(range(15))
LARGE_SPECIALS = (4899, 4900)
SPECIAL_ORIGINALS = SMALL_SPECIALS + LARGE_SPECIALS
COVERAGE_RANGES = ((0, 170), (0, 20), (20, 70), (70, 170))


class GenerationError(RuntimeError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise GenerationError(message)


def load_module(name: str, relative: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, ROOT / relative)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load {ROOT / relative}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


base = load_module("elkies28_column_blocks_lookup_base", BASE_GENERATOR)
replay = load_module("elkies28_column_blocks_replay_data", REPLAY_GENERATOR)
EXPECTED_INPUTS = {name: replay.HASHES[name] for name in
                   ("Columns.txt", "RelationInput.txt", "RelationInteger.csr")}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def atomic_write(path: Path, payload: bytes, mode: int = 0o644) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.is_file() and path.read_bytes() == payload:
        return
    descriptor, temporary_name = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    try:
        os.fchmod(descriptor, mode)
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(payload)
        os.replace(temporary_name, path)
    except BaseException:
        try:
            os.unlink(temporary_name)
        except FileNotFoundError:
            pass
        raise


def write_or_check(path: Path, payload: bytes, check: bool, dry_run: bool,
                   mode: int = 0o644) -> None:
    if dry_run:
        return
    if check:
        require(path.is_file(), f"check failed: missing {path}")
        require(path.read_bytes() == payload, f"check failed: content differs at {path}")
    else:
        atomic_write(path, payload, mode)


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


def load_columns(input_dir: Path) -> list[base.ColumnLabel]:
    columns: list[base.ColumnLabel] = []
    primality: dict[int, bool] = {}
    with (input_dir / "Columns.txt").open(encoding="ascii") as handle:
        for line_number, line in enumerate(handle, 1):
            fields = line.split()
            require(len(fields) == 3, f"Columns.txt:{line_number}: expected three fields")
            original, p = int(fields[0]), int(fields[1])
            label = fields[2]
            require(original == len(columns), f"nonconsecutive original at line {line_number}")
            if p not in primality:
                primality[p] = prime(p)
            require(primality[p], f"composite rational prime {p} at original {original}")
            match = re.fullmatch(r"r([0-9]+)", label)
            if match:
                raw_root: int | None = int(match.group(1))
                require(0 <= raw_root < p and C1 % p != 0,
                        f"invalid ordinary raw root at original {original}")
            else:
                require(re.fullmatch(r"j[123]", label) is not None,
                        f"invalid special label at original {original}")
                raw_root = None
            columns.append(base.ColumnLabel(original, p, label, raw_root))
    require(len(columns) == ORIGINALS, f"wrong original column count {len(columns)}")
    require(len({(c.rational_prime, c.label) for c in columns}) == ORIGINALS,
            "duplicate (prime,label) column keys")
    require(sum(c.ordinary for c in columns) == 92928, "wrong ordinary original count")
    actual_specials = tuple(c.original for c in columns if not c.ordinary)
    require(actual_specials == SPECIAL_ORIGINALS,
            f"special original positions changed: {actual_specials}")
    require(all(columns[j].rational_prime == 48463 for j in LARGE_SPECIALS),
            "originals 4899/4900 must be the two special columns above 48463")
    return columns


@dataclass(frozen=True)
class CsrAudit:
    keep: tuple[int, ...]
    keep_sha256: str
    nonzero_entries: int
    row_nonzero_counts: tuple[int, ...]
    requested_rows: dict[int, tuple[tuple[int, int], ...]]


def stream_csr(input_dir: Path) -> CsrAudit:
    """Derive retention only after this complete all-row signed-support pass."""
    support = bytearray(ORIGINALS)
    odd = bytearray(ORIGINALS)
    nonzero_entries = 0
    row_counts: list[int] = []
    requested: dict[int, tuple[tuple[int, int], ...]] = {}
    path = input_dir / "RelationInteger.csr"
    with path.open(encoding="ascii") as handle:
        header = handle.readline().split()
        require(header == ["#", "rows", str(ROWS), "columns", str(ORIGINALS)],
                f"wrong CSR header: {header!r}")
        for row in range(ROWS):
            line = handle.readline()
            require(line != "", f"CSR ended before row {row}")
            entries: list[tuple[int, int]] = []
            previous = -1
            for token in line.split():
                column_text, exponent_text = token.split(":", 1)
                original, exponent = int(column_text), int(exponent_text)
                require(previous < original < ORIGINALS and exponent != 0,
                        f"invalid signed CSR entry at row {row}: {token}")
                support[original] = 1
                if exponent % 2:
                    odd[original] = 1
                entries.append((original, exponent))
                nonzero_entries += 1
                previous = original
            row_counts.append(len(entries))
            if row < 170:
                requested[row] = tuple(entries)
        require(handle.read(1) == "", "extra data after the declared CSR rows")
    require(len(row_counts) == ROWS, "wrong CSR row count")
    require(support == odd, "nonzero signed support differs from odd support")
    keep = tuple(original for original, present in enumerate(support) if present)
    require(len(keep) == RETAINED, f"wrong retained count {len(keep)}")
    keep_digest = hashlib.sha256()
    for retained, original in enumerate(keep):
        keep_digest.update(f"{retained} {original}\n".encode("ascii"))
    return CsrAudit(keep, keep_digest.hexdigest(), nonzero_entries,
                    tuple(row_counts), requested)


def verify_inputs(input_dir: Path) -> dict[str, dict[str, str]]:
    result: dict[str, dict[str, str]] = {}
    for name, expected in EXPECTED_INPUTS.items():
        path = input_dir / name
        actual = sha256_file(path)
        require(actual == expected,
                f"pinned input SHA-256 mismatch for {name}: expected {expected}, got {actual}")
        result[name] = {"expected": expected, "actual": actual}
    return result


class GlobalLeanSources(base.LeanSources):
    """Batch-parse each Datum module once instead of rescanning it per column."""

    def __init__(self, root: Path):
        super().__init__(root)
        self.module_data: dict[str, dict[tuple[str, str], base.Datum]] = {}

    def datum(self, module: str, name: str) -> base.Datum:
        key = (module, name)
        if key in self.data:
            return self.data[key]
        if module not in self.module_data:
            text = self.text(self.module_path(module))
            parsed: dict[tuple[str, str], base.Datum] = {}
            if module == "K28Special":
                pattern = re.compile(
                    r"(?m)^noncomputable\s+def\s+(column[0-9]+)\s*:\s*Column\s*:=\s*\n?\s*"
                    r"(?:ofPrime|thetaColumn|qColumn)\s+([0-9]+)\s+([0-9]+)\b")
                for match in pattern.finditer(text):
                    datum_name, original, rational_prime = match.groups()
                    datum_key = (module, datum_name)
                    require(datum_key not in parsed, f"duplicate {module}.{datum_name}")
                    parsed[datum_key] = base.Datum(module, datum_name, int(original),
                                                   int(rational_prime), None, None)
            else:
                require(re.fullmatch(r"K28[RQZ][0-9]{3}", module) is not None,
                        f"unsupported Datum module {module}")
                pattern = re.compile(
                    r"(?m)^def\s+(datum[0-9]+)\s*:\s*Datum\s*:=\s*\n"
                    r"\s*⟨\s*([0-9]+),\s*([0-9]+),\s*([0-9]+),\s*([0-9]+),")
                for match in pattern.finditer(text):
                    datum_name, original, rational_prime, raw_root, translated_root = match.groups()
                    datum_key = (module, datum_name)
                    require(datum_key not in parsed, f"duplicate {module}.{datum_name}")
                    parsed[datum_key] = base.Datum(module, datum_name, int(original),
                                                   int(rational_prime), int(raw_root),
                                                   int(translated_root))
            require(parsed, f"no Datum definitions parsed from {module}")
            self.module_data[module] = parsed
            self.data.update(parsed)
        require(key in self.module_data[module], f"missing Datum definition {module}.{name}")
        return self.module_data[module][key]


def locate_special(sources: base.LeanSources, label: base.ColumnLabel,
                   retained: int, root_module: str) -> base.Location:
    """Locate column000…column4900 without widening the existing pilot parser."""
    node = sources.node(root_module)
    steps: list[base.TreeStep] = []
    while node.children:
        children = [sources.node(child) for child in node.children]
        matches = [index for index, child in enumerate(children)
                   if child.start <= label.original < child.start + child.length]
        require(len(matches) == 1, f"special original {label.original} is not uniquely located")
        index = matches[0]
        child = children[index]
        steps.append(base.TreeStep(node.module, child.module, index, len(children),
                                   node.start, node.length))
        node = child
    require(node.module.startswith("K28C"), "special path did not end in a raw leaf")
    offset = label.original - node.start
    require(0 <= offset < len(node.entries), "invalid special raw-leaf offset")
    match = re.fullmatch(r"Elkies28\.(K28Special)\.(column[0-9]+)",
                         node.entries[offset].expression)
    require(match is not None, f"special original {label.original} has an ordinary/raw expression")
    datum = sources.datum(match.group(1), match.group(2))
    require((datum.original, datum.rational_prime, datum.raw_root) ==
            (label.original, label.rational_prime, None),
            f"special Columns.txt mismatch at original {label.original}")
    return base.Location(label.original, retained, None, label, datum, node, offset, tuple(steps))


def audit_global_locations(root: Path, columns: list[base.ColumnLabel],
                           csr: CsrAudit) -> tuple[base.LeanSources,
                                                   dict[int, base.Location],
                                                   dict[int, base.Location]]:
    """Audit all raw columns; retain locations only for globally kept columns."""
    inverse = {original: retained for retained, original in enumerate(csr.keep)}
    sources = GlobalLeanSources(root)
    root_module = sources.presentation_root()
    ordinary: dict[int, base.Location] = {}
    special: dict[int, base.Location] = {}
    ordinary_all = 0
    for label in columns:
        original = label.original
        retained = inverse.get(original)
        if label.ordinary:
            location = sources.locate(original, -1 if retained is None else retained,
                                      None, label, root_module)
            datum = location.datum
            ordinary_all += 1
            require(datum.raw_root is not None and datum.translated_root is not None,
                    f"special Datum reached ordinary raw-root audit at original {original}")
            p, r, t = label.rational_prime, datum.raw_root, datum.translated_root
            require((-C1 * r - K) % p == t % p,
                    f"raw/translated model-change mismatch at original {original}")
            require((t * t * t + A * t + C) % p == 0,
                    f"translated root mismatch at original {original}")
            require((C1 * r**3 + C2 * r**2 + C3 * r + C4) % p == 0,
                    f"raw root mismatch at original {original}")
            if retained is not None:
                ordinary[retained] = location
        else:
            require(retained is not None, f"special original {original} was deleted")
            location = locate_special(sources, label, retained, root_module)
            datum = location.datum
            require(datum.raw_root is None and datum.translated_root is None,
                    f"ordinary Datum reached special audit at original {original}")
            special[retained] = location
    require(ordinary_all == 92928, f"audited ordinary Datum count {ordinary_all}")
    require(len(ordinary) == RETAINED - len(SPECIAL_ORIGINALS),
            f"wrong retained ordinary count {len(ordinary)}")
    require(tuple(sorted(special)) == SPECIAL_ORIGINALS,
            f"retained special positions changed: {tuple(sorted(special))}")
    require(csr.keep[41781] == 41781 and csr.keep[41782] == 41783,
            "first signed-support deletion no longer maps retained 41782 to original 41783")
    for relative in (
        Path("proof/K28GlobalPrime.lean"), Path("proof/K28Arithmetic.lean"),
        Path("proof/K28RootDatum.lean"), Path("proof/K28CompactRoot.lean"),
        Path("proof/K28RawPrimeLookupFinal.lean"),
        Path("proof/K28RawDataLookupMember.lean"),
        Path("proof/K28OrdinaryPresentation.lean"), Path("proof/K28Column.lean"),
        Path("proof/NonScalar/PrimeBridge.lean"), Path("proof/FullData/Matrix.lean"),
        Path("proof/FullData/Projection.lean"), Path("proof/FullData/ProjectionChecks.lean"),
    ):
        sources.text(relative)
    return sources, ordinary, special


def block_range(retained: int, block_size: int) -> tuple[int, int]:
    start = block_size * (retained // block_size)
    return start, min(start + block_size, RETAINED)


def block_name(start: int, stop: int) -> str:
    return f"R{start:05d}R{stop:05d}"


def block_module(start: int, stop: int) -> str:
    return f"NonScalar.GeneratedColumns.Blocks.{block_name(start, stop)}"


def namespace_for_block(start: int, stop: int) -> str:
    return f"Elkies28.{block_module(start, stop)}"


COMMON_TEXT = """-- Generated by scripts/non-scalar/generate_column_blocks.py; do not edit.
-- Generic reusable proofs; no row coordinate or row occurrence occurs here.
import K28RawPrimeLookupFinal
import NonScalar.PrimeBridge

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.GeneratedColumns

noncomputable section

set_option maxRecDepth 1000000

open Elkies28.K28CompactRoot Elkies28.K28RootDatum
open Elkies28.NonScalar.PrimeBridge

/-- Global raw-tree membership plus the exact global keep map identifies a retained prime.
The root certificate carries the audited raw/translated roots and all arithmetic proofs. -/
theorem ordinaryPrime_of_mem (j : Fin 92638) (i : Fin 92945)
    (d : Datum) (hkeep : FullData.keep j = i) (hraw : d.rawColumn = i.val)
    (hc : Elkies28.K28Column.ofDatum d ∈ K28OrdinaryPresentation.rawData) :
    K28OrdinaryPresentation.ordinaryPrime j = primeOfCert (certOfDatum d i) := by
  have hprime : K28OrdinaryPresentation.ordinaryPrime j = d.primeIdeal := by
    change K28OrdinaryPresentation.rawPrime (FullData.keep j) = d.primeIdeal
    rw [hkeep]
    exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hc i hraw
  rw [hprime]
  exact datum_primeIdeal_eq_certOfDatum d i

/-- One generic norm proof shared by every ordinary retained-column wrapper. -/
theorem ordinaryPrime_absNorm_of_eq {j : Fin 92638} {c : RootCert}
    (h : K28OrdinaryPresentation.ordinaryPrime j = primeOfCert c) :
    (K28OrdinaryPresentation.ordinaryPrime j).asIdeal.absNorm = c.p := by
  rw [h]
  exact primeOfCert_absNorm c

/-- Metadata for a genuine non-root special column; no raw-root field exists. -/
structure SpecialColumnTag where
  retained : Fin 92638
  original : Fin 92945
  rationalPrime : ℕ
  label : String

end
end Elkies28.NonScalar.GeneratedColumns
"""


def render_raw_membership(location: base.Location) -> str:
    """One shared tree path per raw leaf, not one path per retained occurrence."""
    module = location.block.module
    lines = [
        f"private theorem rawMem_{module} {{c : Elkies28.K28Column.Column}}",
        f"    (hc : c ∈ Elkies28.{module}.rawData) :",
        "    c ∈ K28OrdinaryPresentation.rawData := by",
    ]
    previous = "hc"
    reversed_steps = list(reversed(location.steps))
    for depth, step in enumerate(reversed_steps):
        current = f"h{depth}"
        is_root = depth == len(reversed_steps) - 1
        target = ("K28OrdinaryPresentation.rawData" if is_root
                  else f"Elkies28.{step.parent}.rawData")
        lines.append(f"  have {current} : c ∈ {target} := by")
        if is_root:
            lines.append(f"    change c ∈ Elkies28.{step.parent}.rawData")
        lines.extend([
            f"    rw [Elkies28.{step.parent}.rawData]",
            "    simp only [List.mem_append]",
            f"    exact {base.append_membership_path(step.child_index, step.child_count, previous)}",
        ])
        previous = current
    lines.extend([f"  exact {previous}", ""])
    return "\n".join(lines)


def render_keep(retained: int, original: int) -> list[str]:
    return [
        f"/-- Globally streamed signed support: retained {retained} is original {original}. -/",
        f"theorem keep_{retained:05d} : FullData.keep ⟨{retained}, by decide⟩ =",
        f"    ⟨{original}, by decide⟩ := by decide",
        "",
    ]


def render_ordinary(location: base.Location) -> str:
    retained, original = location.retained, location.original
    datum = location.datum
    require(datum.raw_root is not None, f"special sent to ordinary renderer at {original}")
    name = f"Elkies28.{datum.module}.{datum.name}"
    lines = render_keep(retained, original)
    lines.extend([
        f"/-- Reusable audited root data: p={datum.rational_prime}, rawRoot={datum.raw_root},",
        f"translatedRoot={datum.translated_root}, original={original}. -/",
        f"noncomputable def rootCert_{retained:05d} : RootCert :=",
        f"  certOfDatum {name} ⟨{original}, by decide⟩",
        "",
        f"theorem ordinaryPrime_{retained:05d} :",
        f"    K28OrdinaryPresentation.ordinaryPrime ⟨{retained}, by decide⟩ =",
        f"      primeOfCert rootCert_{retained:05d} := by",
        f"  exact ordinaryPrime_of_mem _ _ _ keep_{retained:05d} (by decide)",
        f"    (rawMem_{location.block.module} (List.mem_iff_getElem.mpr",
        f"      ⟨{location.block_offset}, by decide, rfl⟩))",
        "",
        f"theorem ordinaryPrime_{retained:05d}_absNorm :",
        f"    (K28OrdinaryPresentation.ordinaryPrime ⟨{retained}, by decide⟩).asIdeal.absNorm =",
        f"      {datum.rational_prime} := by",
        f"  exact ordinaryPrime_absNorm_of_eq ordinaryPrime_{retained:05d}",
        "",
    ])
    return "\n".join(lines)


def render_block(start: int, stop: int, locations: list[base.Location]) -> bytes:
    name = block_name(start, stop)
    lines = [
        "-- Generated by scripts/non-scalar/generate_column_blocks.py; do not edit.",
        f"-- Global retained range [{start},{stop}); {len(locations)} ordinary columns; no row data.",
        "-- Raw-tree membership is shared per raw leaf; norm proofs use one generic theorem.",
        "import NonScalar.GeneratedColumns.Common",
        "",
        f"namespace {namespace_for_block(start, stop)}",
        "",
        "noncomputable section",
        "",
        "set_option maxRecDepth 1000000",
        "",
        "open Elkies28.K28CompactRoot Elkies28.K28RootDatum",
        "open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.GeneratedColumns",
        "",
    ]
    leaf_locations: dict[str, base.Location] = {}
    for location in locations:
        previous = leaf_locations.get(location.block.module)
        if previous is None:
            leaf_locations[location.block.module] = location
        else:
            require(previous.steps == location.steps,
                    f"raw-tree path changed inside {location.block.module}")
    for module in sorted(leaf_locations, key=lambda key: leaf_locations[key].block.start):
        lines.append(render_raw_membership(leaf_locations[module]))
    lines.extend(render_ordinary(location) for location in locations)
    lines.extend(["end", f"end {namespace_for_block(start, stop)}", ""])
    return "\n".join(lines).encode("utf-8")


def render_special(special: dict[int, base.Location]) -> bytes:
    lines = [
        "-- Generated by scripts/non-scalar/generate_column_blocks.py; do not edit.",
        "-- All 17 retained special columns, explicitly tagged and excluded from raw-root APIs.",
        "import NonScalar.GeneratedColumns.Common",
        "",
        "namespace Elkies28.NonScalar.GeneratedColumns.Special",
        "",
        "set_option maxRecDepth 1000000",
        "",
        "open Elkies28.NonScalar.GeneratedColumns",
        "",
    ]
    for retained in sorted(special):
        location = special[retained]
        label = location.label
        require(not label.ordinary, f"ordinary column sent to special renderer at {retained}")
        lines.extend(render_keep(retained, location.original))
        lines.extend([
            f"/-- Special {label.label} above {label.rational_prime}; deliberately no rootCert or ordinaryPrime wrapper. -/",
            f"def special_{retained:05d} : SpecialColumnTag :=",
            f"  ⟨{retained}, {location.original}, {label.rational_prime}, \"{label.label}\"⟩",
            "",
        ])
    lines.extend(["end Elkies28.NonScalar.GeneratedColumns.Special", ""])
    return "\n".join(lines).encode("utf-8")


def render_columns_tsv(columns: list[base.ColumnLabel], csr: CsrAudit,
                       ordinary: dict[int, base.Location], special: dict[int, base.Location],
                       block_size: int) -> bytes:
    lines = ["# retained\toriginal\trational_prime\tlabel\tkind\tblock\tdatum_module\tdatum_name\traw_root\ttranslated_root\traw_leaf\traw_leaf_offset"]
    for retained, original in enumerate(csr.keep):
        label = columns[original]
        if label.ordinary:
            location = ordinary[retained]
            start, stop = block_range(retained, block_size)
            datum = location.datum
            fields = [retained, original, label.rational_prime, label.label, "ordinary",
                      block_name(start, stop), datum.module, datum.name, datum.raw_root,
                      datum.translated_root, location.block.module, location.block_offset]
        else:
            location = special[retained]
            datum = location.datum
            fields = [retained, original, label.rational_prime, label.label, "special",
                      "Special", datum.module, datum.name, "-", "-",
                      location.block.module, location.block_offset]
        lines.append("\t".join(map(str, fields)))
    return ("\n".join(lines) + "\n").encode("ascii")


def coverage_record(start: int, stop: int, columns: list[base.ColumnLabel],
                    csr: CsrAudit, block_size: int) -> dict[str, Any]:
    inverse = {original: retained for retained, original in enumerate(csr.keep)}
    ordinary_occurrences = 0
    special_occurrences = 0
    unique: set[int] = set()
    for row in range(start, stop):
        for original, _ in csr.requested_rows[row]:
            if columns[original].ordinary:
                ordinary_occurrences += 1
                unique.add(inverse[original])
            else:
                special_occurrences += 1
    blocks = sorted({block_range(retained, block_size) for retained in unique})
    digest = hashlib.sha256()
    for retained in sorted(unique):
        digest.update(f"{retained}\n".encode("ascii"))
    modules = [block_module(a, b) for a, b in blocks]
    if special_occurrences:
        modules.insert(0, "NonScalar.GeneratedColumns.Special")
    return {
        "row_start": start, "row_stop": stop,
        "nonzero_entries": sum(csr.row_nonzero_counts[start:stop]),
        "ordinary_occurrences": ordinary_occurrences,
        "special_occurrences": special_occurrences,
        "unique_ordinary_retained": len(unique),
        "ordinary_retained_min": min(unique) if unique else None,
        "ordinary_retained_max": max(unique) if unique else None,
        "unique_ordinary_retained_sha256": digest.hexdigest(),
        "unique_hash_format": "one decimal retained index and newline per ascending unique ordinary column",
        "required_ordinary_blocks": [
            {"name": block_name(a, b), "module": block_module(a, b),
             "retained_start": a, "retained_stop": b} for a, b in blocks
        ],
        "required_modules_including_special": modules,
        "special_module_required": bool(special_occurrences),
    }


def generate(args: argparse.Namespace) -> dict[str, Any]:
    root = args.root.resolve()
    base.ROOT = root
    input_dir = args.input if args.input.is_absolute() else root / args.input
    output_dir = args.output if args.output.is_absolute() else root / args.output
    private_dir = args.private if args.private.is_absolute() else root / args.private
    output_relative = output_dir.relative_to(root)
    private_relative = private_dir.relative_to(root)
    require(args.block_size > 0, "block size must be positive")
    input_hashes = verify_inputs(input_dir)
    columns = load_columns(input_dir)
    csr = stream_csr(input_dir)
    sources, ordinary, special = audit_global_locations(root, columns, csr)
    require(set(ordinary).isdisjoint(special), "ordinary/special retained overlap")

    rendered: dict[Path, bytes] = {output_relative / "Common.lean": COMMON_TEXT.encode("utf-8")}
    block_records: list[dict[str, Any]] = []
    for start in range(0, RETAINED, args.block_size):
        stop = min(start + args.block_size, RETAINED)
        locations = [ordinary[j] for j in range(start, stop) if j in ordinary]
        relative = output_relative / "Blocks" / f"{block_name(start, stop)}.lean"
        payload = render_block(start, stop, locations)
        rendered[relative] = payload
        leaf_modules: list[str] = []
        for location in locations:
            if location.block.module not in leaf_modules:
                leaf_modules.append(location.block.module)
        block_records.append({
            "name": block_name(start, stop), "module": block_module(start, stop),
            "namespace": namespace_for_block(start, stop), "path": str(relative),
            "retained_start": start, "retained_stop": stop,
            "ordinary_count": len(locations),
            "special_retained_excluded": [j for j in range(start, stop) if j in special],
            "raw_leaf_modules": leaf_modules,
            "bytes": len(payload), "sha256": sha256_bytes(payload),
        })
    special_payload = render_special(special)
    rendered[output_relative / "Special.lean"] = special_payload
    columns_payload = render_columns_tsv(columns, csr, ordinary, special, args.block_size)
    rendered[output_relative / "Columns.tsv"] = columns_payload
    all_lines = [
        "-- Generated by scripts/non-scalar/generate_column_blocks.py; do not edit.",
        "-- Import-only aggregator; its full all-column compilation is intentionally not run.",
        "import NonScalar.GeneratedColumns.Special",
        *(f"import {record['module']}" for record in block_records),
        "",
    ]
    rendered[output_relative / "All.lean"] = "\n".join(all_lines).encode("utf-8")

    forbidden = re.compile(r"(?m)^\s*(?:axiom|opaque)\b|\b(?:sorry|admit)\b")
    for relative, payload in rendered.items():
        if relative.suffix == ".lean":
            text = payload.decode("utf-8")
            require(forbidden.search(text) is None, f"forbidden proof construct in {relative}")

    generator_hash = sha256_file(root / GENERATOR)
    source_hashes = {str(GENERATOR): generator_hash,
                     str(BASE_GENERATOR): sha256_file(root / BASE_GENERATOR),
                     str(REPLAY_GENERATOR): sha256_file(root / REPLAY_GENERATOR)}
    source_hashes.update({str(path): digest for path, digest in sources.hashes.items()})
    coverage = {f"{start}:{stop}": coverage_record(start, stop, columns, csr, args.block_size)
                for start, stop in COVERAGE_RANGES}
    report = {
        "schema": "elkies28-global-retained-column-blocks-v1",
        "generator": {"path": str(GENERATOR), "sha256": generator_hash},
        "input_sha256": input_hashes,
        "source_sha256": {path: source_hashes[path] for path in sorted(source_hashes)},
        "global_mapping": {
            "method": "ascending union of nonzero original columns after streaming all 149155 signed CSR rows",
            "relation_input_role": "SHA-256 pinned; not used to choose retained columns",
            "rows_streamed": ROWS, "original_columns": ORIGINALS,
            "retained_columns": RETAINED, "deleted_columns": ORIGINALS - RETAINED,
            "nonzero_csr_entries": csr.nonzero_entries,
            "ordinary_retained": len(ordinary), "special_retained": len(special),
            "canonical_mapping_sha256": csr.keep_sha256,
            "canonical_mapping_format": "one 'retained original' decimal pair and newline per entry",
            "columns_tsv": str(output_relative / "Columns.tsv"),
            "columns_tsv_sha256": sha256_bytes(columns_payload),
            "first_deletion": {"retained": 41782, "original": 41783},
            "special_originals_and_retained": list(SPECIAL_ORIGINALS),
            "special_48463_retained": list(LARGE_SPECIALS),
            "odd_support_equals_nonzero_support": True,
        },
        "block_design": {
            "retained_block_bound": args.block_size, "block_count": len(block_records),
            "stable_name": "R{start:05d}R{stop:05d}; half-open retained-coordinate range",
            "row_dependent": False,
            "raw_tree_paths": "one shared private membership theorem per raw leaf within a block",
            "ordinary_wrappers": "rootCert_NNNNN, keep_NNNNN, ordinaryPrime_NNNNN, ordinaryPrime_NNNNN_absNorm",
            "generic_theorems": [
                "Elkies28.NonScalar.GeneratedColumns.ordinaryPrime_of_mem",
                "Elkies28.NonScalar.GeneratedColumns.ordinaryPrime_absNorm_of_eq",
            ],
            "special_policy": "Special.lean emits only keep_NNNNN and special_NNNNN : SpecialColumnTag; special columns never enter render_ordinary",
            "numeric_raw_index_inequality_proofs": False,
        },
        "blocks": block_records,
        "special_module": {
            "module": "NonScalar.GeneratedColumns.Special",
            "path": str(output_relative / "Special.lean"),
            "bytes": len(special_payload), "sha256": sha256_bytes(special_payload),
            "entries": [
                {"retained": retained, "original": special[retained].original,
                 "rational_prime": special[retained].label.rational_prime,
                 "label": special[retained].label.label,
                 "tag": f"Elkies28.NonScalar.GeneratedColumns.Special.special_{retained:05d}",
                 "keep_theorem": f"Elkies28.NonScalar.GeneratedColumns.Special.keep_{retained:05d}"}
                for retained in sorted(special)
            ],
        },
        "coverage": coverage,
        "outputs": {
            str(relative): {"bytes": len(payload), "sha256": sha256_bytes(payload)}
            for relative, payload in sorted(rendered.items(), key=lambda item: str(item[0]))
        },
        "totals": {
            "generated_files": len(rendered),
            "generated_bytes": sum(map(len, rendered.values())),
            "lean_files": sum(path.suffix == ".lean" for path in rendered),
            "lean_bytes": sum(len(payload) for path, payload in rendered.items() if path.suffix == ".lean"),
            "raw_leaf_membership_lemmas": sum(len(record["raw_leaf_modules"]) for record in block_records),
        },
        "validation": {
            "pinned_hashes": "verified against scripts/non-scalar/replay_data.py",
            "all_csr_rows_streamed": True,
            "all_92928_original_ordinary_datums_audited": True,
            "all_17_special_columns_tagged_and_excluded": True,
            "lean_compilation": "not run by generator; representative receipts are separate private files",
            "full_all_column_lean_build": False,
        },
    }
    report_relative = private_relative / "plan.json"
    report_payload = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("utf-8")

    if args.check:
        expected = {path for path in rendered}
        actual = {path.relative_to(root) for path in output_dir.rglob("*") if path.is_file()}
        require(actual == expected,
                f"check failed: output file set differs; extra={sorted(map(str, actual-expected))}, missing={sorted(map(str, expected-actual))}")
    if not args.dry_run and not args.check:
        private_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
        private_dir.chmod(0o700)
    for relative, payload in rendered.items():
        write_or_check(root / relative, payload, args.check, args.dry_run)
    write_or_check(root / report_relative, report_payload, args.check, args.dry_run, 0o600)
    return {
        "retained": RETAINED, "ordinary": len(ordinary), "special": len(special),
        "blocks": len(block_records), "files": len(rendered),
        "bytes": sum(map(len, rendered.values())),
        "mapping_sha256": csr.keep_sha256, "report": report_relative,
        "report_sha256": sha256_bytes(report_payload), "coverage": coverage,
    }


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--input", type=Path, default=INPUT_DIR)
    parser.add_argument("--output", type=Path, default=OUTPUT_DIR)
    parser.add_argument("--private", type=Path, default=PRIVATE_DIR)
    parser.add_argument("--block-size", type=int, default=BLOCK_SIZE)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true",
                      help="require byte-exact generated outputs and private plan without rewriting")
    mode.add_argument("--dry-run", action="store_true")
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    try:
        result = generate(args)
    except (GenerationError, base.GenerationError, OSError, UnicodeError, ValueError, KeyError, json.JSONDecodeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    print(json.dumps({key: value for key, value in result.items() if key != "coverage"},
                     indent=2, sort_keys=True, default=str))
    for interval, record in result["coverage"].items():
        print(f"coverage {interval}: unique_ordinary={record['unique_ordinary_retained']} "
              f"ordinary_blocks={len(record['required_ordinary_blocks'])} "
              f"special_module={record['special_module_required']}")
    if args.check:
        print("check passed: all generated blocks, mapping, and private plan are byte-exact")
    elif args.dry_run:
        print("dry-run passed: no files written; Lean compilation not run")
    else:
        print("generation complete; representative Lean compilation is a separate step")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
