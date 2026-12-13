#!/usr/bin/env python3
"""Bounded external discovery for literal residual slots 31,...,63 only.

No matrix/class-group computation or general integer factorization is performed.
Only packed literal positions, the selected CSR rows, their producer lines and
raw columns are decoded.  Slot 31 is required; at most three later viable rows
are retained.  External records are data only, never Lean equations.
`--check` reproduces and byte-compares both outputs without writing.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
import traceback

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
OUT = HERE.parent
GENERATION = HERE.parents[1]
sys.path.insert(0, str(GENERATION / "row-cert-data"))
sys.path.insert(0, str(GENERATION / "residual-relation-batch" / "worker-b"))
import generate as frozen  # noqa: E402
import pilot as prior  # noqa: E402

SLOTS = list(range(31, 64))
SCALAR_TAIL_START = 133640


def json_bytes(value) -> bytes:
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    assert __debug__, "validation requires assertions enabled"
    cpu0, wall0 = time.process_time(), time.perf_counter()
    prior.use(HERE)
    frozen.verify_norm_definition()
    dims = ROOT / "proof" / "KrylovData" / "Dims.lean"
    kernel = ROOT / "proof" / "K28CertifiedRowKernel.lean"
    assert "def pivotCount : Nat := 83418" in dims.read_text(encoding="utf-8")
    kernel_text = kernel.read_text(encoding="utf-8")
    assert "def certifiedRow" in kernel_text
    assert "certifiedRow_natAdd" in kernel_text
    prior.use(dims)
    prior.use(kernel)
    residual_path = ROOT / "proof" / "KrylovData" / "Tables" / "ResidualRow.lean"
    # Exactly 33 literal slots: required 31 plus at most 32 newly inspected slots.
    residual = frozen.packed_slots(residual_path, "residualRowPage",
                                   frozen.RESIDUAL_COUNT, 64, 18, SLOTS)
    assert residual[31] == 70298
    non_scalar = {k: residual[k] for k in SLOTS if residual[k] < SCALAR_TAIL_START}
    source_rows = set(non_scalar.values())
    assert len(source_rows) <= 32 and 70298 in source_rows
    producers = prior.selected_relation_inputs(source_rows)
    codes = frozen.packed_slots(ROOT / "proof" / "FullData" / "Payload.lean", "rowCodePage",
                                frozen.ROWS, 16, 586, sorted(source_rows))
    decoded = {source: frozen.decode_raw_row(codes[source], source)
               for source in sorted(source_rows)}
    raw_coordinates = {x["rawCoordinate"] for entries in decoded.values() for x in entries}
    columns = prior.targeted_columns(raw_coordinates)
    # Retention is checked only for these bounded raw coordinates for obstacle
    # reporting; the subsequent Lean proofs do not rely on retained labels.
    raw_to_retained, _ = prior.actual_keep_inverse(raw_coordinates)
    outcomes = []
    viable = []
    for slot in SLOTS:
        source = residual[slot]
        certified_position = frozen.PIVOT_COUNT + slot
        summary = {"residualIndex": slot, "sourceRowTested": source,
                   "certifiedPosition": certified_position}
        if source >= SCALAR_TAIL_START:
            summary.update({"status": "skipped-scalar-tail",
                            "externalCriterion": "source >= 133640"})
            outcomes.append(summary)
            continue
        occurrence = {"family": "residual", "candidateK": certified_position,
                      "residualIndex": slot, "sourceRow": source}
        try:
            record = frozen.build_record(source, producers[source], decoded[source],
                                         raw_to_retained, columns, [occurrence])
            record["residualIndex"] = slot
            record["certifiedPosition"] = certified_position
            record["rawCSR"]["packedRowCodeNat"] = codes[source]
            record["exactPositionRelation"] = (
                f"KrylovData.residualRow {slot} = {source}; certified position {certified_position}")
            duplicates = sorted({x["rationalPrime"] for x in record["selectedDatumCoordinates"]
                                 if 1 < sum(y["rationalPrime"] == x["rationalPrime"]
                                           for y in record["selectedDatumCoordinates"])})
            if record["candidateAcceptedForSmallPilot"] and not duplicates:
                summary["independentRecordCheck"] = prior.independent_record_check(record, codes[source])
                summary.update({
                    "status": "accepted-exact-external-record",
                    "rawEntries": len(decoded[source]), "normSign": record["normSign"],
                    "selected": len(record["selectedDatumCoordinates"]),
                    "smallRational": sum(x["supportClass"] == "small_rational"
                                         for x in record["rawCSR"]["entries"]),
                    "selectedRationalPrimes": [x["rationalPrime"]
                                              for x in record["selectedDatumCoordinates"]],
                    "remainingCofactor": record["remainingCofactor"],
                    "unaccountedEntries": record["unaccountedNonzeroDecodedEntries"],
                    "obstacles": record["obstacles"],
                })
                viable.append(record)
            else:
                summary.update({"status": "rejected-by-exact-certificate-check",
                                "obstacles": record["obstacles"],
                                "duplicateSelectedRationalPrimes": duplicates,
                                "remainingCofactor": record["remainingCofactor"],
                                "unaccountedEntries": record["unaccountedNonzeroDecodedEntries"]})
        except Exception as exc:
            # This rejection is only a candidate/data outcome, never impossibility.
            # Preserve all source provenance even on candidate failure.
            summary.update({"status": "candidate-tool-or-literal-failure",
                            "exceptionType": type(exc).__name__, "exception": str(exc),
                            "traceback": traceback.format_exc()})
        outcomes.append(summary)
    assert any(x["status"] == "accepted-exact-external-record" and x["residualIndex"] == 31
               for x in outcomes), "required slot31 did not pass exact replay"
    # Always inspect the entire bounded slot range before retaining the first
    # four acceptable records, including the required slot 31.
    viable.sort(key=lambda x: x["residualIndex"])
    retained = viable[:4]
    retained_triples = [(x["residualIndex"], x["sourceRowTested"], x["certifiedPosition"])
                        for x in retained]
    assert retained_triples[0] == (31, 70298, 83449)
    assert len({slot for slot, _, _ in retained_triples}) <= 4
    summary = {
        "schema": "elkies28.localized-residual-row-batch-four.discovery.v1",
        "status": "external-exact-bounded-discovery-not-a-lean-proof",
        "literalSlotsInspected": SLOTS,
        "newLiteralSlotLimit": 32,
        "onlyRequiredSlot31AndSlots32To63": True,
        "nonScalarCandidateCount": len(non_scalar),
        "decodedCsrRowsRestrictedToNonScalarCandidates": sorted(source_rows),
        "literalResidualSlotsRebuilt": {str(k): residual[k] for k in SLOTS},
        "pivotCountReadFromKrylovDataDims": frozen.PIVOT_COUNT,
        "viableTriplesAll": [[x["residualIndex"], x["sourceRowTested"], x["certifiedPosition"]]
                             for x in viable],
        "retainedTriples": [list(x) for x in retained_triples],
        "retainedCount": len(retained),
        "outcomes": outcomes,
        "noGeneralIntegerFactorizationOrClassComputation": True,
    }
    accepted = {
        "schema": "elkies28.localized-residual-row-batch-four.accepted.v1",
        "status": "external-data-for-later-independent-Lean-proof-only",
        "retainedTriples": [list(x) for x in retained_triples],
        "records": retained,
        "inputSourcesAndSha256": {
            path.relative_to(ROOT).as_posix(): {
                "bytes": path.stat().st_size, "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
            for path in sorted(frozen.USED_SOURCES)},
    }
    outputs = {OUT / "discovery.json": json_bytes(summary), OUT / "accepted.json": json_bytes(accepted)}
    if args.check:
        for path, expected in outputs.items():
            assert path.is_file() and path.read_bytes() == expected, f"discovery mismatch: {path}"
    else:
        for path, payload in outputs.items():
            path.write_bytes(payload)
    print(json.dumps({"status": "check-pass" if args.check else "discovered",
                      "retainedTriples": [list(x) for x in retained_triples],
                      "viableTriplesAll": summary["viableTriplesAll"],
                      "candidateOutcomes": [{key: x[key] for key in
                                             ("residualIndex", "sourceRowTested", "status")}
                                            for x in outcomes]}, indent=2))


if __name__ == "__main__":
    main()
