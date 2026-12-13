#!/usr/bin/env python3
"""Lead's isolated exact-data replay for source 31408, not a proof classifier."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import importlib.util

_spec = importlib.util.spec_from_file_location(
    "isolated_residual_31408_producer", Path(__file__).with_name("generate.py"))
assert _spec is not None and _spec.loader is not None
producer = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(producer)


def main() -> None:
    out = Path(__file__).resolve().parent
    root = out.parents[3]
    production = root / "proof" / "K28ResidualRow31408.lean"
    before = production.read_bytes()
    # Keep the concurrent Lean input completely out of the writer's reach.
    producer.TARGET = out / "lead-generated.lean"
    producer.main()
    generated = producer.TARGET.read_bytes()
    after = production.read_bytes()
    assert generated == after == before
    result = {
        "outcome": "independent exact-data and literal-source replay passed",
        "sourceRow": 31408,
        "residualSlot": 1,
        "certifiedPosition": 83419,
        "expectedSourceSha256": "5ac0bfb17faabfe16327fe6d859ec4ad2839b26bfcf3ea0a2787bb9609ef57fb",
        "productionSourceSha256": hashlib.sha256(before).hexdigest(),
        "generatedSourceSha256": hashlib.sha256(generated).hexdigest(),
        "byteIdentical": True,
        "productionUnchangedByLeadReplay": True,
        "level": "external exact-data replay; original production proof checked separately by Lean",
        "productionFamilyAndGenerationNotImplied": True,
    }
    assert result["productionSourceSha256"] == result["expectedSourceSha256"]
    (out / "lead-input-validation.json").write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
