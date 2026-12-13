#!/usr/bin/env python3
"""Bounded exact discovery for source rows 2,...,9 (eight rows maximum).

Differences from the frozen row-cert-data generator, which is imported only as
an exact arithmetic/leaf decoder and is never modified:
* no row-0 control and no preference/reordering by Krylov occurrence;
* candidates are tested consecutively and the scan stops at the first success;
* only the eight requested FullData.rowCode slots are materialized;
* FullData.invCode is evaluated only at actual support coordinates, followed
  by keepCode at just the proposed retained slots (no full keep/raw array);
* Columns.txt is read only through the maximum requested support coordinate;
* pivot/residual packed tables are traversed but only matches to rows 2..9 are
  retained, rather than materializing either complete table.

All norm division is by primes in the actual decoded support.  Nonzero deleted
entries, a non-unit residual cofactor, unclassified factors, and failed datum
checks remain explicit obstacles; nothing is forced to zero.
"""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
from pathlib import Path
import re
import sys
import time

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
FROZEN_DIR = HERE.parent.parent / "row-cert-data"
sys.path.insert(0, str(FROZEN_DIR))
import generate as frozen  # noqa: E402

FULL = ROOT / "proof" / "FullData"
DATA = ROOT / "research" / "elkies28-rank" / "data"


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def targeted_columns(raw_coordinates: set[int], cache: dict[int, dict]) -> None:
    """Read only through max(raw_coordinates), retaining only requested lines."""
    missing = raw_coordinates - set(cache)
    if not missing:
        return
    path = DATA / "Columns.txt"
    frozen.USED_SOURCES.add(path)
    maximum = max(missing)
    with path.open(encoding="utf-8") as handle:
        for expected_raw, line in enumerate(handle):
            if expected_raw > maximum:
                break
            raw_text, prime_text, label = line.split()
            assert int(raw_text) == expected_raw
            if expected_raw in missing:
                cache[expected_raw] = {
                    "rationalPrime": int(prime_text), "label": label}
    assert missing <= set(cache), sorted(missing - set(cache))


def retained_for_support(raw_coordinates: set[int]) -> dict[int, int]:
    """Invert only actual support slots, and verify the reverse keep equation."""
    path = FULL / "Projection.lean"
    inverse = frozen.packed_slots(path, "invCodePage", frozen.RAW, 64, 17,
                                  raw_coordinates)
    assert set(inverse) == raw_coordinates
    retained_values = {v for v in inverse.values() if v < frozen.RETAINED}
    for raw, value in inverse.items():
        assert value < frozen.RETAINED or value == frozen.RETAINED, (raw, value)
    keep = frozen.packed_slots(path, "keepCodePage", frozen.RETAINED, 64, 17,
                               retained_values)
    result = {}
    for raw, retained in inverse.items():
        if retained < frozen.RETAINED:
            assert keep[retained] == raw, (raw, retained, keep[retained])
            result[raw] = retained
        else:
            assert retained not in keep
    return result


def packed_matches(path: Path, page: str, count: int, per_page: int,
                   width: int, wanted_values: set[int]) -> dict[int, list[int]]:
    """Traverse packed slots but materialize only requested source-row matches."""
    body = frozen.source_text(path).split(
        f"private def {page} (p : Nat) : Nat :=\n", 1)[1].split("\n\n", 1)[0]
    lines = iter(body.splitlines())
    found = {value: [] for value in wanted_values}

    def go(lo: int, hi: int) -> None:
        line = next(lines).strip()
        match = re.fullmatch(r"if p < ([0-9]+) then", line)
        if match:
            mid = int(match[1])
            assert lo < mid < hi
            go(lo, mid)
            assert next(lines).strip() == "else"
            go(mid, hi)
        else:
            assert hi == lo + 1 and re.fullmatch(r"0x[0-9a-fA-F]+", line)
            value = int(line, 16)
            assert value >> (width * per_page) == 0
            for index in range(lo * per_page,
                               min((lo + 1) * per_page, count)):
                digit = value & ((1 << width) - 1)
                value >>= width
                assert 0 <= digit < frozen.ROWS
                if digit in wanted_values:
                    found[digit].append(index)

    go(0, (count + per_page - 1) // per_page)
    assert next(lines, None) is None
    return found


def certified_occurrences(candidate_rows: list[int]) -> dict[int, list[dict]]:
    wanted = set(candidate_rows)
    pivots = packed_matches(
        ROOT / "proof" / "KrylovData" / "Tables" / "PivotRow.lean",
        "pivotRowPage", frozen.PIVOT_COUNT, 64, 18, wanted)
    residuals = packed_matches(
        ROOT / "proof" / "KrylovData" / "Tables" / "ResidualRow.lean",
        "residualRowPage", frozen.RESIDUAL_COUNT, 64, 18, wanted)
    result = {i: [] for i in candidate_rows}
    for i in candidate_rows:
        result[i].extend({"family": "pivot", "candidateK": k, "sourceRow": i}
                         for k in pivots[i])
        result[i].extend({"family": "residual",
                          "candidateK": frozen.PIVOT_COUNT + j,
                          "residualIndex": j, "sourceRow": i}
                         for j in residuals[i])
    return result


def relation_input(source_row: int) -> dict:
    # frozen.relation_inputs retains only this tiny prefix, not matrix/raw data.
    value = frozen.relation_inputs(source_row + 1)[source_row]
    assert value["relationInputLine"] == source_row + 1
    return value


def peak_working_set_bytes() -> int | None:
    if sys.platform != "win32":
        return None
    class Counters(ctypes.Structure):
        _fields_ = [("cb", ctypes.c_ulong),
                    ("PageFaultCount", ctypes.c_ulong),
                    ("PeakWorkingSetSize", ctypes.c_size_t),
                    ("WorkingSetSize", ctypes.c_size_t),
                    ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                    ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                    ("PagefileUsage", ctypes.c_size_t),
                    ("PeakPagefileUsage", ctypes.c_size_t)]
    counters = Counters()
    counters.cb = ctypes.sizeof(counters)
    get_current = ctypes.windll.kernel32.GetCurrentProcess
    get_current.restype = ctypes.c_void_p
    get_memory = ctypes.windll.psapi.GetProcessMemoryInfo
    get_memory.argtypes = [ctypes.c_void_p, ctypes.POINTER(Counters), ctypes.c_ulong]
    get_memory.restype = ctypes.c_int
    ok = get_memory(get_current(), ctypes.byref(counters), counters.cb)
    return int(counters.PeakWorkingSetSize) if ok else None


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-candidates", type=int, default=8)
    parser.add_argument("--out", type=Path, default=HERE.parent / "discovery.json")
    args = parser.parse_args()
    assert 1 <= args.max_candidates <= 8
    assert __debug__, "assertions are validation checks; do not use python -O"
    wall0, cpu0 = time.perf_counter(), time.process_time()

    candidate_rows = list(range(2, 2 + args.max_candidates))
    frozen.verify_norm_definition()
    codes = frozen.packed_slots(FULL / "Payload.lean", "rowCodePage",
                                frozen.ROWS, 16, 586, candidate_rows)
    assert set(codes) == set(candidate_rows)
    occurrences = certified_occurrences(candidate_rows)
    columns: dict[int, dict] = {}
    attempts = []
    accepted = None
    for i in candidate_rows:
        entries = frozen.decode_raw_row(codes[i], i)
        targeted_columns({x["rawCoordinate"] for x in entries}, columns)
        keep_inverse = retained_for_support({x["rawCoordinate"] for x in entries})
        record = frozen.build_record(i, relation_input(i), entries, keep_inverse,
                                     columns, occurrences[i])
        # Strengthen the external fit test: every actual certified occurrence is
        # a non-self source-position lookup, as required for the Lean literal.
        assert all(x["candidateK"] != i for x in occurrences[i])
        attempts.append(record)
        print(json.dumps({"sourceRow": i,
                          "accepted": record["candidateAcceptedForSmallPilot"],
                          "rawEntries": len(entries),
                          "selected": len(record["selectedDatumCoordinates"]),
                          "deleted": len(record["deletedRawCoordinates"]),
                          "remainingCofactor": record["remainingCofactor"],
                          "obstacles": record["obstacles"],
                          "occurrences": occurrences[i]}), flush=True)
        if record["candidateAcceptedForSmallPilot"]:
            accepted = record
            break

    attempted = {x["sourceRowTested"] for x in attempts}
    unattempted = [i for i in candidate_rows if i not in attempted]
    hashes = {relative(path): hashlib.sha256(path.read_bytes()).hexdigest()
              for path in sorted(frozen.USED_SOURCES)}
    result = {
        "schema": "elkies28.localized-row-batch.exact-discovery.v1",
        "scope": {
            "sourceRangeAllowed": [2, 9],
            "candidateRowsRequested": candidate_rows,
            "candidateCodesMaterialized": len(codes),
            "candidateRowsAttempted": [x["sourceRowTested"] for x in attempts],
            "candidateRowsNotAttemptedAfterStop": unattempted,
            "stopAtFirstSuccess": True,
            "noPositiveControlOrFrozenPilotModification": True,
            "targetedInvThenKeepChecks": True,
            "noFullMatrixRowRawArrayMaterialization": True,
            "certifiedTablesTraversedWithOnlyMatchesRetained": True,
            "noClassGroupBDFFullEliminationOrAnalyticSearch": True,
            "externalDiscoveryOnly": True,
        },
        "algorithmDifferencesFromFrozenGenerator": [
            "Consecutive source rows 2 onward; no source-row-0 control and no occurrence-priority reordering.",
            "Use actual FullData.invCode at each support raw coordinate, then actual keepCode at only the proposed retained coordinate.",
            "Retain only requested Columns.txt entries and only certified-table matches for source rows 2..9.",
            "Stop at first fully accepted candidate; rejected rows retain all decoded nonzero entries and obstacles.",
        ],
        "attempts": attempts,
        "acceptedCandidate": accepted,
        "unattemptedAfterStop": unattempted,
        "normInputSource": "Frozen raw_norm_and_factors/build_record; no general factorization and no deleted-entry deletion shortcut.",
        "resourceUse": {
            "pythonProcessCpuSeconds": time.process_time() - cpu0,
            "wallSeconds": time.perf_counter() - wall0,
            "peakWorkingSetBytes": peak_working_set_bytes(),
            "pythonProcessesUsedConcurrently": 1,
        },
        "inputSha256": hashes,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8")
    print(json.dumps({
        "output": str(args.out),
        "attempted": [x["sourceRowTested"] for x in attempts],
        "acceptedSourceRow": None if accepted is None else accepted["sourceRowTested"],
        "unattemptedAfterStop": unattempted,
        "resourceUse": result["resourceUse"],
        "caveat": "bounded external exact discovery; no Lean row theorem by itself",
    }, indent=2))


if __name__ == "__main__":
    main()
