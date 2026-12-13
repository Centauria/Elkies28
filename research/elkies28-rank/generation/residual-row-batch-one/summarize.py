#!/usr/bin/env python3
"""Validate actual whole-file receipts and emit compact result evidence."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
OUT = HERE.parent
SOURCE = ROOT / "proof" / "K28ResidualRowBatchOne.lean"
TARGETS = ((19, 100165, 83437), (20, 67279, 83438),
           (21, 62450, 83439), (22, 86721, 83440))


def sha(path: Path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def main():
    text = SOURCE.read_text(encoding="utf-8")
    assert not re.search(r"\b(sorry|admit|native_decide|unsafe)\b", text)
    current_hash = sha(SOURCE)
    attempts = []
    for number in (1, 2):
        path = OUT / f"attempt{number}.result.json"
        if path.is_file():
            receipt = json.loads(path.read_text(encoding="utf-8"))
            assert receipt["attempt"] == number
            assert "-j1" in receipt["command"]
            assert receipt["wallLimitSeconds"] == 720
            assert receipt["sourceSha256Before"] == receipt["sourceSha256After"]
            attempts.append(receipt)
    latest = attempts[-1] if attempts else None
    compiled = bool(latest and latest["returnCode"] == 0 and
                    latest["sourceSha256After"] == current_hash and
                    latest["oleanExists"] and latest["ileanExists"])
    success_log = Path(latest["stdout"]).read_text(encoding="utf-8") if compiled else ""
    prefix = "Elkies28.K28ResidualRowBatchOne."
    results = []
    for slot, source, certified in TARGETS:
        name = f"Source{source}.localizedResidualRow{source}"
        bridge = f"Source{source}.certifiedRow_{certified}"
        transported = f"Source{source}.localizedResidualRow{source}_at_certifiedIndex"
        for theorem in (name, bridge, transported):
            base = theorem.rsplit(".", 1)[-1]
            assert re.search(rf"\btheorem {re.escape(base)}\b", text)
            assert re.search(rf"\bassert_axioms_only {re.escape(base)}\b", text)
            results.append({"name": theorem,
                            "sourceDeclarationPresent": True,
                            "assertAxiomsOnlyPresent": True,
                            "compilerAxiomCheckVerified": f"axioms ok: {prefix}{theorem} uses" in success_log,
                            "compilerSignatureFound": f"theorem {prefix}{theorem} :" in success_log})
    compiled = compiled and all(x["compilerAxiomCheckVerified"] and x["compilerSignatureFound"]
                                for x in results)
    assert text.count("assert_axioms_only") == 12
    validation = json.loads((OUT / "validation.json").read_text(encoding="utf-8"))
    assert validation["allFourAccepted"]
    assert validation["residualSlotsRebuiltFromResidualRow"] == {
        str(slot): source for slot, source, _ in TARGETS}
    files = {}
    for path in (SOURCE, HERE, OUT / "run_lean.py", OUT / "targets.json",
                 OUT / "validation.json", HERE.with_name("summarize.py")):
        if path.is_file():
            files[path.relative_to(ROOT).as_posix()] = {"sha256": sha(path), "bytes": path.stat().st_size}
    olean = ROOT / ".lake" / "build" / "lib" / "lean" / "K28ResidualRowBatchOne.olean"
    ilean = ROOT / ".lake" / "build" / "lib" / "lean" / "K28ResidualRowBatchOne.ilean"
    files[".lake/build/lib/lean/K28ResidualRowBatchOne.olean"] = {"sha256": sha(olean),
        "bytes": olean.stat().st_size if olean.is_file() else None}
    files[".lake/build/lib/lean/K28ResidualRowBatchOne.ilean"] = {"sha256": sha(ilean),
        "bytes": ilean.stat().st_size if ilean.is_file() else None}
    status = "compiled-and-audited" if compiled else ("attempted-failed" if attempts else "not-compiled")
    data = {
        "schema": "elkies28.localized-residual-row-batch-one.result.v1",
        "status": status,
        "sourceMatchesLatestSuccessfulReceipt": compiled,
        "requestedResults": results,
        "attempts": attempts,
        "recordsValidation": validation["independentRecordChecks"],
        "briefingDataSourceNote": ("The briefing names pilot.json, which is absent. "
            "The actual existing producer output discovery.json was used as bounded discovery only; "
            "Lean imports no external matrix truth."),
        "hashes": files,
        "replayCommand": "python -B research/elkies28-rank/generation/residual-row-batch-one/generate.py --check",
        "compilerCommand": ("lake env lean -j1 -o "
            ".lake/build/lib/lean/K28ResidualRowBatchOne.olean -i "
            ".lake/build/lib/lean/K28ResidualRowBatchOne.ilean "
            "proof/K28ResidualRowBatchOne.lean"),
    }
    (OUT / "report.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    lines = [f"# Residual row batch one: {status}", "",
             "The requested briefing path `worker-b/pilot.json` does not exist. The existing ",
             "`worker-b/discovery.json` was used as bounded discovery only; no external matrix truth is assumed by Lean.", "",
             "| attempt | elapsed seconds | return code | timed out | source hash matches current | OLean hash |",
             "|---:|---:|---:|:---:|:---:|---|"]
    for x in attempts:
        lines.append(f"| {x['attempt']} | {x['elapsedSeconds']:.3f} | {x['returnCode']} | "
                     f"{str(x['timedOut']).lower()} | {str(x['sourceSha256After'] == current_hash).lower()} | "
                     f"`{x['oleanSha256']}` |")
    lines += ["", "The 12 declared results cover, for each of the four actual rows: the direct",
              "localized matrix relation, literal certified-index bridge, and transported relation.",
              "`assert_axioms_only` is present for each result; a compiled status requires the latest",
              "whole-file attempt to have actual return code zero, explicit OLean/ILean artifacts, and",
              "an unchanged matching source hash.", "", f"Source SHA-256: `{current_hash}`.", "",
              "Deterministic input replay: `" + data["replayCommand"] + "`.", "",
              "Compiler logs and exact receipt JSON files are retained beside this report; see `report.json`",
              "for every exit code, artifact hash, theorem name, and raw-data validation result."]
    (OUT / "REPORT.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(json.dumps({"status": status, "attemptReturnCodes": [x["returnCode"] for x in attempts],
                      "sourceSha256": current_hash, "resultsAudited": len(results)}, indent=2))


if __name__ == "__main__":
    main()
