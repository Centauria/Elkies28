"""Revalidate, then extract the compact rank-20 residue-detection certificate.

This is exact external discovery, not a Lean theorem or class-generation proof.
Run this file with the session's designated Python interpreter.
"""

import hashlib
import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import replay


def main() -> None:
    result = json.loads((HERE / "result.json").read_text(encoding="utf-8"))
    assert result["rank"] == 20
    assert result["search"]["rawScanLimit"] == 92945
    assert result["search"]["lastRawVisited"] == 92944
    replay.check()  # It raises on any source or selected-residue mismatch.
    rows = [record["characterBits"] for record in result["selectedRecords"]]
    assert replay.exact_rank(rows) == 20
    assert all(len(row) == 22 for row in rows)
    summary = {
        "schema": "retained-residue-detection-rank20-v1",
        "status": "external-discovery-not-Lean-not-generation",
        "interpretation": (
            "An exact F2 rank certificate for local residue-square data at "
            "source-linked retained raw-data columns. It is not ordinary "
            "class independence, ordinary modulo-two generation, or δ = 0."
        ),
        "rank": 20,
        "search": result["search"],
        "integralReplay": result["integralReplay"],
        "bitMatrix": rows,
        "selectedRecords": result["selectedRecords"],
    }
    encoded = (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8")
    target = HERE / "rank20-selected.json"
    if target.exists() and target.read_bytes() != encoded:
        raise RuntimeError("Compact certificate changed; review before replacing it")
    target.write_bytes(encoded)
    print(f"COMPACT_CERTIFICATE: rank=20; records={len(rows)}; retained-prime arithmetic still requires Lean")
    print(f"OUTPUT: {target.name}; SHA256={hashlib.sha256(encoded).hexdigest().upper()}")
    for index, record in enumerate(result["selectedRecords"]):
        print(
            f"row {index}: raw={record['raw']}, retained={record['retained']}, "
            f"p={record['rationalPrime']}, datum={record['datum']}, source={record['archiveSource']}"
        )


if __name__ == "__main__":
    main()
