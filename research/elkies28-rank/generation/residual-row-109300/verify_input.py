#!/usr/bin/env python3
"""Rebuild the single row-109300 record from literal sources, without writes
outside this owned directory.  This is exact external input validation, not a
Lean theorem or a generation/mod-two-surjectivity claim.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
GENERATION = HERE.parents[1]
WORKER = GENERATION / "residual-relation-batch" / "worker-b"
sys.path.insert(0, str(GENERATION / "row-cert-data"))
sys.path.insert(0, str(WORKER))
import generate as frozen  # noqa: E402
import pilot  # noqa: E402


def main() -> None:
    assert __debug__, "validation assertions must remain enabled"
    source_path = WORKER / "discovery.json"
    document = json.loads(source_path.read_text(encoding="utf-8"))
    matches = [x for x in document["attempts"] if x.get("sourceRowTested") == 109300]
    assert len(matches) == 1
    record = matches[0]
    frozen.verify_norm_definition()

    codes = frozen.packed_slots(ROOT / "proof" / "FullData" / "Payload.lean",
                                "rowCodePage", frozen.ROWS, 16, 586, [109300])
    code = codes[109300]
    assert code == record["rawCSR"]["packedRowCodeNat"]
    decoded = frozen.decode_raw_row(code, 109300)
    entries = record["rawCSR"]["entries"]
    assert decoded == [{k: x[k] for k in
                        ("rawCoordinate", "signedField", "signedCoefficient")}
                       for x in entries]
    residual = frozen.packed_slots(ROOT / "proof" / "KrylovData" / "Tables" /
                                   "ResidualRow.lean", "residualRowPage",
                                   frozen.RESIDUAL_COUNT, 64, 18, [18])
    assert residual[18] == 109300

    raw_coordinates = {x["rawCoordinate"] for x in entries}
    keep, retention = pilot.actual_keep_inverse(raw_coordinates)
    assert all(x["retainedCoordinate"] == keep[x["rawCoordinate"]] for x in entries)
    assert record["retentionLookupProof"] == {
        "rawToRetained": retention["rawToRetained"], "deletedSentinel": 92638}
    columns = pilot.targeted_columns(raw_coordinates)
    producers = pilot.selected_relation_inputs({109300})
    rebuilt = frozen.build_record(109300, producers[109300], decoded, keep, columns,
        [{"family": "residual", "candidateK": 83436,
          "residualIndex": 18, "sourceRow": 109300}])

    supplied = dict(record)
    for key in ("residualIndex", "certifiedPosition", "retentionLookupProof",
                "exactPositionRelation"):
        supplied.pop(key)
    supplied["rawCSR"] = dict(supplied["rawCSR"])
    supplied["rawCSR"].pop("packedRowCodeNat")
    assert supplied == rebuilt
    independent = pilot.independent_record_check(record, code)
    assert independent["accepted"] and independent["selectedDatumArithmeticChecks"] == 14

    output = {
        "status": "pass",
        "sourceRow": 109300,
        "residualIndex": 18,
        "certifiedPosition": 83436,
        "signedAlgebraicNorm": rebuilt["algebraicNorm"],
        "remainingCofactor": rebuilt["remainingCofactor"],
        "rawRetainedPrimeCoefficientDatum": [
            {"raw": x["rawCoordinate"], "retained": x["retainedCoordinate"],
             "prime": x["rationalPrime"], "field": x["signedField"],
             "coefficient": x["signedCoefficient"], "class": x["supportClass"],
             "datum": x.get("datum", {}).get("datumName")}
            for x in entries],
        "independentRecordCheck": independent,
        "sourceDiscoverySha256": hashlib.sha256(source_path.read_bytes()).hexdigest(),
        "conventions": {
            "csr": "FullData.rowCode 109300, base 131072*32 little-endian signed fields",
            "keep": "actual invCode(raw), then keepCode(retained)=raw; raw 47066 -> retained 47062",
            "norm": "scaledRaw with c1=64023127168000; algebraicNorm is negative, absNorm is its natAbs",
            "producer": "RelationInput.txt line 109301 supplies a=8531390670796, b=3",
            "scope": "external semantic replay only; no Lean theorem inferred by this script",
        },
    }
    out = HERE.parent / "semantic-replay.json"
    out.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
