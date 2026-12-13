#!/usr/bin/env python3
"""Validate the retained row-89675 source and complete Lean attempt logs.

This script launches no Lean process and never changes the production source.
It turns the exact input replay plus the actual compiler logs into one concise
receipt; it intentionally fails instead of upgrading an incomplete attempt.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve()
OUT = HERE.parent
ROOT = HERE.parents[4]
SOURCE = ROOT / "proof" / "K28ResidualRow89675.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "Elkies28.K28ResidualRow89675.residualRow89675OrdinaryPrime_eq":
        {"propext", "Classical.choice", "Quot.sound"},
    "Elkies28.K28ResidualRow89675.localizedResidualRow89675":
        {"propext", "Classical.choice", "Quot.sound"},
    "Elkies28.K28ResidualRow89675.certifiedRow_83421":
        {"propext", "Quot.sound"},
    "Elkies28.K28ResidualRow89675.localizedResidualRow89675_at_certifiedIndex":
        {"propext", "Classical.choice", "Quot.sound"},
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    certificate = json.loads((OUT / "input-certificate.json").read_text(encoding="utf-8"))
    record = certificate["selectedRecord"]
    text = SOURCE.read_text(encoding="utf-8")
    entries = record["rawCSR"]["entries"]
    selected = record["selectedDatumCoordinates"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    assert (record["sourceRowTested"], record["residualTableIndex"],
            record["certifiedResidualPosition"], record["selectedResidualK"],
            record["sourceOnlyNonScalarOrdinal"]) == (89675, 3, 83421, 2, 2)
    replay = certificate["packedResidualReplay"]
    assert replay["decodedSource"] == 89675
    assert replay["reconstructedSourceOnlyOrdinal"] == 2
    assert replay["reconstructedSelectedK"] == 2
    assert (len(entries), len(selected), len(small)) == (21, 13, 8)
    assert not record["deletedRawCoordinates"]
    assert not record["unaccountedNonzeroDecodedEntries"]
    assert record["remainingCofactor"] == 1 and record["factorizationComplete"]
    assert record["algebraicNorm"] == record["absoluteNorm"]
    assert record["factorProduct"] == record["absoluteNorm"]
    assert all(x["signedCoefficient"] == x["expectedRawPrincipalExponentFromNormAtom"]
               for x in selected)
    for entry in entries:
        raw = entry["rawCoordinate"]
        evidence = next(x for x in certificate["targetedKeepEvidence"]
                        if x["rawCoordinate"] == raw)
        assert evidence["invCode"] == entry["retainedCoordinate"]
        assert evidence["keepAtInvCode"] == raw
    required_fragments = [
        "Amod.mulVec (characterEvaluation χ) (89675 : Fin 149155) = 0",
        "theorem certifiedRow_83421 : certifiedRow (83421 : Fin 92618) = (89675 : Fin 149155)",
        "change KrylovData.residualRow 3 = 89675",
        "Function.Injective (fun i => ordinaryPrime (residualRow89675Retained i))",
        "(residualRow89675Datum i).primeIdeal.asIdeal.under ℤ",
        "rawPrincipalExponents_primeOfCert_of_norm",
        "below (rawPrime (residualRow89675Bad j)) = residualRow89675BadPrime j",
        "SmallNine (residualRow89675BadPrime j)",
    ]
    assert all(fragment in text for fragment in required_fragments)
    assert text.count("assert_axioms_only") == 4
    assert not re.search(r"\b(sorry|admit|native_decide|hrows|hgen|ordinaryPiModTwo)\b", text)

    attempts = []
    axiom_audit = {}
    for number in (1, 2):
        result_path = OUT / f"attempt{number}.result.json"
        if not result_path.exists():
            continue
        result = json.loads(result_path.read_text(encoding="utf-8"))
        stdout = (OUT / f"attempt{number}.stdout.log").read_text(encoding="utf-8")
        stderr = (OUT / f"attempt{number}.stderr.log").read_text(encoding="utf-8")
        assert Path(result["source"]) == SOURCE
        assert result["wallLimitSeconds"] == 720
        assert result["singleThreadOption"] == "-j1"
        assert digest(SOURCE) == result["sourceSha256Before"] == result["sourceSha256After"]
        assert result["sourceUnchangedDuringAttempt"]
        assert result["returnCode"] == 0 and not result["timedOut"], (
            f"attempt {number} is not a successful complete relation", result)
        assert result["oleanExists"] and result["ileanExists"]
        declared = dict(re.findall(
            r"axioms ok:\s+([^\s]+)\s+uses\s+\[([^]]*)\]", stdout))
        printed = dict(re.findall(
            r"'([^']+)'\s+depends on axioms:\s+\[([^]]*)\]", stdout))
        assert set(declared) == set(printed) == set(EXPECTED), (declared, printed)
        for name, expected in EXPECTED.items():
            actual_declared = {x.strip() for x in declared[name].split(",") if x.strip()}
            actual_printed = {x.strip() for x in printed[name].split(",") if x.strip()}
            assert actual_declared == actual_printed == expected
            assert actual_printed <= ALLOWED
            axiom_audit[name] = sorted(actual_printed)
        attempts.append({
            "attempt": number,
            "returnCode": result["returnCode"],
            "elapsedSeconds": result["elapsedSeconds"],
            "timedOut": result["timedOut"],
            "command": result["displayCommand"],
            "sourceSha256": result["sourceSha256After"],
            "olean": result["olean"],
            "oleanSha256": result["oleanSha256"],
            "ilean": result["ilean"],
            "ileanSha256": result["ileanSha256"],
            "stderrBytes": len(stderr.encode("utf-8")),
            "stdoutBytes": len(stdout.encode("utf-8")),
        })
    assert attempts, "no successful complete attempt"
    final = {
        "schema": "elkies28.localized-residual-row-89675.final-validation.v1",
        "status": "success",
        "scope": "one actual localized source-row relation only; no family/generation/rank/surjectivity claim",
        "sourceRow": 89675,
        "selectedResidualK": 2,
        "sourceOnlyNonScalarOrdinal": 2,
        "residualTableIndex": 3,
        "certifiedResidualPosition": 83421,
        "producerAB": [record["a"], record["b"]],
        "algebraicNorm": str(record["algebraicNorm"]),
        "normSign": record["normSign"],
        "absoluteNormFactorCount": len(record["absoluteNormFactorization"]),
        "rawEntries": len(entries),
        "selectedDatums": len(selected),
        "smallNineEntries": len(small),
        "selectedCoefficients": [x["signedCoefficient"] for x in selected],
        "selectedRawPrincipalExponents": [
            x["expectedRawPrincipalExponentFromNormAtom"] for x in selected],
        "selectedRawCoordinates": [x["rawCoordinate"] for x in selected],
        "selectedRetainedCoordinates": [x["retainedCoordinate"] for x in selected],
        "selectedRationalPrimes": [x["rationalPrime"] for x in selected],
        "badRawCoordinates": [x["rawCoordinate"] for x in small],
        "badRationalPrimes": [x["rationalPrime"] for x in small],
        "deletedNonzero": len(record["deletedRawCoordinates"]),
        "unaccountedNonzero": len(record["unaccountedNonzeroDecodedEntries"]),
        "independentReplay": "pass",
        "leanAttempts": attempts,
        "assertAxiomsOnly": axiom_audit,
        "proofSource": "proof/K28ResidualRow89675.lean",
        "proofSourceSha256": digest(SOURCE),
    }
    (OUT / "final-validation.json").write_text(
        json.dumps(final, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(final, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
