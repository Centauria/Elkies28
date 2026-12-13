#!/usr/bin/env python3
"""Bounded exact discovery for one explicitly named residual source row.

Only source 34672 (residual slot 0) is tried first; source 31408 (slot 1) is
an explicit backup.  One CSR slot and its one residual-table slot are decoded.
Raw columns, inverse/keep slots, and Datum sources are touched only at actual
nonzero support coordinates.  No complete table or rawData scan is performed.
The immutable row-cert-data helper supplies exact decoding/arithmetic routines;
all candidate-specific checks and outputs are local to this directory.
"""
from __future__ import annotations

import argparse
import ast
import ctypes
import hashlib
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
FROZEN_DIR = HERE.parent.parent / "row-cert-data"
sys.path.insert(0, str(FROZEN_DIR))
import generate as frozen  # noqa: E402

FULL = ROOT / "proof" / "FullData"
DATA = ROOT / "research" / "elkies28-rank" / "data"
CANDIDATES = {34672: (0, 83418), 31408: (1, 83419)}


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def targeted_columns(raw_coordinates: set[int], cache: dict[int, dict]) -> None:
    """Read Columns.txt only through the largest requested raw coordinate."""
    wanted = set(raw_coordinates) - set(cache)
    if not wanted:
        return
    maximum = max(wanted)
    path = DATA / "Columns.txt"
    frozen.USED_SOURCES.add(path)
    with path.open(encoding="utf-8") as handle:
        for index, line in enumerate(handle):
            if index in wanted:
                raw_text, prime_text, label = line.split()
                assert int(raw_text) == index
                cache[index] = {"rationalPrime": int(prime_text), "label": label}
            if index >= maximum:
                break
    assert wanted <= set(cache)


def relation_input(source_row: int) -> tuple[int, list[int]]:
    """Stream only through line source_row+1; never materialize all rows."""
    path = DATA / "RelationInput.txt"
    frozen.USED_SOURCES.add(path)
    with path.open(encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, start=1):
            if line_number == source_row + 1:
                values = ast.literal_eval(line.strip())
                assert isinstance(values, list) and len(values) == 4
                assert all(isinstance(x, int) for x in values)
                return line_number, values
    raise AssertionError(f"missing RelationInput line {source_row + 1}")


def retained_for_support(raw_coordinates: set[int]) -> dict[int, int]:
    """Actual invCode only at support, then keepCode at proposed slots only."""
    keeps: dict[int, int] = {}
    for raw in sorted(raw_coordinates):
        retained = frozen.packed_slots(
            FULL / "Projection.lean", "invCodePage", frozen.RAW,
            64, 17, [raw]
        )[raw]
        keeps[retained] = raw
    confirmed = frozen.packed_slots(
        FULL / "Projection.lean", "keepCodePage", frozen.RETAINED,
        64, 17, sorted(keeps)
    )
    assert all(confirmed[r] == raw for r, raw in keeps.items())
    return {raw: retained for retained, raw in keeps.items()}


def peak_working_set_bytes() -> int:
    class Counters(ctypes.Structure):
        _fields_ = [(name, ctypes.c_size_t if index == 2 else ctypes.c_ulong)
                    for index, name in enumerate([
                        "cb", "pageFaultCount", "peakWorkingSetSize",
                        "workingSetSize", "quotaPeakPagedPoolUsage",
                        "quotaPagedPoolUsage", "quotaPeakNonPagedPoolUsage",
                        "quotaNonPagedPoolUsage", "pagefileUsage",
                        "peakPagefileUsage",
                    ])]
    counters = Counters()
    ok = ctypes.windll.psapi.GetProcessMemoryInfo(
        ctypes.windll.kernel32.GetCurrentProcess(),
        ctypes.byref(counters), ctypes.sizeof(counters)
    )
    if ok == 0:
        return None
    return counters.peakWorkingSetSize


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-row", type=int, default=34672,
                        choices=sorted(CANDIDATES))
    parser.add_argument("--out", type=Path,
                        default=HERE.parent / "discovery.json")
    args = parser.parse_args()
    assert __debug__, "assertions are required validation checks"
    i = args.source_row
    residual_index, certified_position = CANDIDATES[i]
    cpu0, wall0 = time.process_time(), time.perf_counter()
    frozen.verify_norm_definition()
    line_number, metadata = relation_input(i)
    codes = frozen.packed_slots(
        FULL / "Payload.lean", "rowCodePage", frozen.ROWS, 16, 586, [i]
    )
    residual_slot = frozen.packed_slots(
        ROOT / "proof" / "KrylovData" / "Tables" / "ResidualRow.lean",
        "residualRowPage", frozen.RESIDUAL_COUNT, 64, 18, [residual_index]
    )[residual_index]
    assert residual_slot == i
    entries = frozen.decode_raw_row(codes[i], i)
    coordinates = {entry["rawCoordinate"] for entry in entries}
    keeps = retained_for_support(coordinates)
    columns: dict[int, dict] = {}
    targeted_columns(coordinates, columns)
    occurrence = {
        "family": "residual",
        "candidateK": certified_position,
        "residualIndex": residual_index,
        "sourceRow": residual_slot,
    }
    record = frozen.build_record(i, {
        "relationInputLine": line_number,
        "producerMetadata": metadata,
    }, entries, {raw: r for raw, r in keeps.items()}, columns, [occurrence])
    assert record["naturalCertifiedFamilyOccurrences"] == [occurrence]
    result = {
        "schema": "elkies28.localized-residual-row-zero.exact-discovery.v1",
        "scope": {
            "primarySourceRow": 34672,
            "backupSourceRow": 31408,
            "sourceRowTested": i,
            "relationInputLine": line_number,
            "knownResidualIndex": residual_index,
            "certifiedPosition": certified_position,
            "singleCSRSlotMaterialized": True,
            "singleResidualTableSlotChecked": residual_slot == i,
            "targetedInvThenKeepChecks": True,
            "noFullMatrixOrRawDataScan": True,
            "noGF2RecomputationOrAnalyticInput": True,
            "externalDiscoveryOnly": True,
        },
        "attempts": [record],
        "acceptedCandidate": record if record["candidateAcceptedForSmallPilot"] else None,
        "inputSha256": {
            relative(path): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(frozen.USED_SOURCES)
        },
        "resourceUse": {
            "pythonProcessCpuSeconds": time.process_time() - cpu0,
            "wallSeconds": time.perf_counter() - wall0,
            "peakWorkingSetBytes": peak_working_set_bytes(),
            "pythonProcessesUsedConcurrently": 1,
        },
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8")
    print(json.dumps({
        "sourceRow": i,
        "residualIndex": residual_index,
        "certifiedPosition": certified_position,
        "producerMetadata": metadata,
        "rawEntries": len(entries),
        "selected": len(record["selectedDatumCoordinates"]),
        "small": len(entries) - len(record["selectedDatumCoordinates"]),
        "deletedNonzero": len(record["deletedRawCoordinates"]),
        "remainingCofactor": record["remainingCofactor"],
        "accepted": record["candidateAcceptedForSmallPilot"],
        "obstacles": record["obstacles"],
        "rawSupport": [
            {"raw": x["rawCoordinate"], "prime": x["rationalPrime"],
             "coefficient": x["signedCoefficient"],
             "class": x["supportClass"],
             "retained": x["retainedCoordinate"]}
            for x in record["rawCSR"]["entries"]
        ],
        "resourceUse": result["resourceUse"],
    }, indent=2))


if __name__ == "__main__":
    main()
