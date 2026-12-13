#!/usr/bin/env python3
"""Read-only verification of generated cutoff/replay artifacts. Never runs GP."""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
import re
import sys

assert __debug__
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUT = HERE / "out" / "replay1"


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def main():
    for name in ("audit_retained.py", "replay_pairs.py", "verify_artifacts.py"):
        compile((HERE / name).read_text(encoding="utf-8"), name, "exec")
    audit = json.loads((HERE / "retained-audit.json").read_text(encoding="utf-8"))
    assert audit["status"] == "LITERAL_RETAINED_MAX_OBTAINED"
    assert audit["auditScriptSha256"] == sha256(HERE / "audit_retained.py")
    assert audit["retainedCount"] == 92638 and audit["rawCount"] == 92945
    assert audit["retainedDatumRows"] == 92621 and audit["retainedSpecialRows"] == 17
    assert audit["deletedCount"] == audit["deletedDatumRows"] == 307
    assert audit["retainedBelowMaximum"] == 1202629
    assert audit["retainedDatumDegreeOneAbsNormMaximum"] == 1202629
    assert audit["retainedSpecialBelowMaximum"] == 48463
    assert audit["strictIdealFactorLimitForAllRetainedPrimes"] == 1202630
    assert [r["raw"] for r in audit["allMaximumRecords"]] == [92942, 92943, 92944]
    assert [r["retained"] for r in audit["allMaximumRecords"]] == [92635, 92636, 92637]
    assert {r["below"] for r in audit["allMaximumRecords"]} == {1202629}
    assert {r["absNormIfDatum"] for r in audit["allMaximumRecords"]} == {1202629}
    audit_hashes = json.loads((HERE / "source-hashes.json").read_text(encoding="utf-8"))
    checked_hashes = 0
    for section, join_key in (("corePaths", None), ("rootModules", None), ("rawLeaves", None)):
        for relative, value in audit_hashes[section].items():
            path = ROOT / "proof" / "roots" / f"{relative}.lean" if section == "rootModules" else ROOT / relative
            assert path.is_file(), relative
            digest = value["sha256"] if isinstance(value, dict) else value
            assert sha256(path) == digest, relative
            checked_hashes += 1

    command = json.loads((OUT / "command.json").read_text(encoding="utf-8"))
    assert command["addressLimitBytes"] == 2147483648
    assert command["timeoutSeconds"] == 240 and command["parentTimeoutSeconds"] == 260
    assert command["cutoffExclusive"] == 1202630
    assert command["gpScriptSha256"] == sha256(HERE / "pairs-retained-cutoff.gp")
    assert command["retainedDatumLabelsSha256"] == sha256(HERE / "retained-datum-labels.txt")
    assert command["retainedAuditSha256"] == sha256(OUT / "executed-retained-audit.json")
    labels = (HERE / "retained-datum-labels.txt").read_text(encoding="utf-8").splitlines()
    assert len(labels) == 92621
    for label in labels:
        p, t, raw, retained = map(int, json.loads(label))
        assert p < 1202630 and 0 <= t < p and 0 <= retained < 92638
        assert 0 <= raw < 92945
    assert len({json.loads(label)[2] for label in labels}) == 92621
    assert len({json.loads(label)[3] for label in labels}) == 92621
    assert (OUT / "executed-retained-datum-labels.txt").read_bytes() == (HERE / "retained-datum-labels.txt").read_bytes()

    gp_text = (HERE / "pairs-retained-cutoff.gp").read_text(encoding="utf-8")
    assert gp_text.count("red=idealred(nf,[W,1]);") == 231
    assert gp_text.count("F=idealfactor(nf,J,1202630);") == 231
    assert gp_text.count("fb=(idealfactorback(nf,F)==J)") == 231
    assert gp_text.count("lookup(F[k,1],F[k,2])") == 231
    assert gp_text.count("idealhnf(nf,v[1],x-v[2])") == 1
    assert gp_text.count("for(") == 1
    for forbidden in ("bnfinit", "bnfisprincipal", "bnrinit", "bnfcertify", "idealfromgens", "abort("):
        assert forbidden not in gp_text, forbidden

    outcomes = json.loads((OUT / "outcomes.json").read_text(encoding="utf-8"))
    assert outcomes["status"] == "VERIFIED_BOUNDED_PAIR_COMPLETION"
    assert outcomes["returnCode"] == 23 and outcomes["exit23IsNotCertificate"]
    assert "HNF input" in outcomes["idealfactorLimitInputFormWarning"]
    rows = outcomes["outcomes"]
    assert len(rows) == outcomes["statusCount"] == 231
    assert outcomes["candidateCount"] == 0 and outcomes["candidates"] == []
    assert not outcomes["arithmeticErrorsDetected"] and not outcomes["parentTimeout"]
    assert outcomes["elapsedMs"] <= 240000
    for ordinal, (i, j) in enumerate(itertools.combinations(range(22), 2)):
        row = rows[ordinal]
        assert (row["ordinal"], row["i"], row["j"]) == (ordinal, i, j)
        assert (row["factorback"], row["labelsChecked"],
                row["retainedLabelsComplete"], row["candidate"]) == (0, 0, 0, 0)
        assert row["degreeOne"] in (0, 1)
        status_path = OUT / f"status-{i}-{j}.txt"
        assert sha256(status_path) == row["statusSha256"]
        status = status_path.read_text(encoding="utf-8")
        assert f"i={i};j={j};left_square=1;right_square=1;left_norm=1;right_norm=1;reduction_identity=1;cutoff=1202630;factorback=0;degree_one={row['degreeOne']};labels_checked=0;retained_labels_complete=0;candidate=0;" in status
    assert len(list(OUT.glob("candidate-*.gp"))) == 0
    assert len(list(OUT.glob("status-*.txt"))) == 231

    scalar = json.loads((HERE / "idealfactor-scalar-control.result.json").read_text(encoding="utf-8-sig"))
    assert scalar["exitCode"] == 0 and scalar["timeoutSeconds"] == 30
    scalar_stdout = (HERE / "idealfactor-scalar-control.stdout.txt").read_text(encoding="utf-8")
    assert "SCALAR_STRICT_LIMIT_CONTROL_PASS" in scalar_stdout
    assert "Mat([[2, [2, 0, 0]~, 1, 3, 1], 1])" in scalar_stdout
    for name in ("idealfactor-control", "idealfactor-unramified-control"):
        result = json.loads((HERE / f"{name}.result.json").read_text(encoding="utf-8-sig"))
        assert result["exitCode"] == 1 and result["timeoutSeconds"] == 30
        assert "LIM_3_FACTORS=" in (HERE / f"{name}.stdout.txt").read_text(encoding="utf-8")
    result = {
        "status": "ARTIFACT_GUARDS_PASS_NOT_LEAN_PROOF",
        "gpExecutedByVerifier": False,
        "rawSourceFilesRehashed": checked_hashes,
        "retainedBelowMaximum": audit["retainedBelowMaximum"],
        "retainedDatumDegreeOneAbsNormMaximum": 1202629,
        "retainedSpecialBelowMaximum": 48463,
        "pairOutcomes": len(rows),
        "degreeOneAndPrimeBoundGuardPasses": sum(row["degreeOne"] for row in rows),
        "nonDegreeOneOrBoundGuardRejections": sum(1-row["degreeOne"] for row in rows),
        "candidates": 0,
        "hNFIdealfactorLimitDiscrepancyReported": True,
        "pythonCompileWarnings": [],
    }
    text = json.dumps(result, indent=2) + "\n"
    (HERE / "verification.json").write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
