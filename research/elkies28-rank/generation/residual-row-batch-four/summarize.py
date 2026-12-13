#!/usr/bin/env python3
"""Audit actual compiler/replay receipts and emit the scoped batch-four report."""
from __future__ import annotations

import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
OUT = HERE.parent
SOURCE = ROOT / "proof" / "K28ResidualRowBatchFour.lean"
TARGETS = ((31, 70298, 83449), (34, 56179, 83452),
           (35, 38939, 83453), (36, 124919, 83454))
OLEAN = OUT / "K28ResidualRowBatchFour.olean"
ILEAN = OUT / "K28ResidualRowBatchFour.ilean"


def sha(path: Path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def file_info(path: Path):
    return {"sha256": sha(path), "bytes": path.stat().st_size if path.is_file() else None}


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
    assert len(attempts) <= 2
    latest = attempts[-1] if attempts else None
    compiled = bool(latest and latest["returnCode"] == 0 and not latest["timedOut"] and
                    latest["sourceSha256After"] == current_hash and
                    latest["oleanExists"] and latest["ileanExists"] and
                    OLEAN.is_file() and ILEAN.is_file())
    success_log = Path(latest["stdout"]).read_text(encoding="utf-8") if compiled else ""
    normalized_log = re.sub(r"\s+", " ", success_log)
    prefix = "Elkies28.K28ResidualRowBatchFour."
    results = []
    for slot, source, certified in TARGETS:
        triple = (
            (f"Source{source}.localizedResidualRow{source}",
             ["propext", "Classical.choice", "Quot.sound"]),
            (f"Source{source}.certifiedRow_{certified}", ["propext", "Quot.sound"]),
            (f"Source{source}.localizedResidualRow{source}_at_certifiedIndex",
             ["propext", "Classical.choice", "Quot.sound"]),
        )
        for theorem, expected_axioms in triple:
            base = theorem.rsplit(".", 1)[-1]
            full_name = prefix + theorem
            axiom_list = "[" + ", ".join(expected_axioms) + "]"
            assert re.search(rf"\btheorem {re.escape(base)}\b", text)
            assert re.search(rf"\bassert_axioms_only {re.escape(base)}\b", text)
            results.append({
                "name": full_name,
                "residualSlot": slot,
                "sourceRow": source,
                "certifiedPosition": certified,
                "sourceDeclarationPresent": True,
                "assertAxiomsOnlyPresent": True,
                "expectedExactAxioms": expected_axioms,
                "compilerAxiomCheckExact": (
                    f"axioms ok: {full_name} uses {axiom_list}" in normalized_log),
                "printAxiomsExact": (
                    f"'{full_name}' depends on axioms: {axiom_list}" in normalized_log),
                "compilerSignatureFound": f"theorem {full_name} :" in normalized_log,
            })
    theorem_audit = all(x["compilerAxiomCheckExact"] and x["printAxiomsExact"] and
                        x["compilerSignatureFound"] for x in results)
    compiled = compiled and theorem_audit
    assert text.count("assert_axioms_only") == 12
    validation = json.loads((OUT / "validation.json").read_text(encoding="utf-8"))
    assert validation["allFourAccepted"]
    assert validation["residualSlotsRebuiltFromResidualRow"] == {
        str(slot): source for slot, source, _ in TARGETS}
    discovery = json.loads((OUT / "discovery.json").read_text(encoding="utf-8"))
    assert discovery["literalSlotsInspected"] == list(range(31, 64))
    assert discovery["newLiteralSlotLimit"] == 32
    assert len(discovery["outcomes"]) == 33
    assert discovery["retainedTriples"] == [list(x) for x in TARGETS]
    discovery_replay_path = OUT / "discovery-replay.result.json"
    discovery_replay = json.loads(discovery_replay_path.read_text(encoding="utf-8"))
    discovery_ok = (discovery_replay["returnCode"] == 0 and
                    not discovery_replay["timedOut"] and
                    discovery_replay["artifactsUnchanged"] and
                    discovery_replay["retainedTriples"] == [list(x) for x in TARGETS])

    replay_stdout = OUT / "replay.stdout.log"
    replay_stderr = OUT / "replay.stderr.log"
    replay_result_path = OUT / "replay.result.json"
    replay_command = [sys.executable, "-B", str(HERE.with_name("generate.py")), "--check"]
    replay_before = current_hash
    started_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    started = time.perf_counter()
    timed_out = False
    try:
        completed = subprocess.run(replay_command, cwd=ROOT, capture_output=True,
                                   text=True, encoding="utf-8", timeout=120, check=False)
        replay_rc = completed.returncode
        replay_out, replay_err = completed.stdout, completed.stderr
    except subprocess.TimeoutExpired as error:
        timed_out = True
        replay_rc = None
        replay_out = error.stdout or ""
        replay_err = error.stderr or ""
        if isinstance(replay_out, bytes):
            replay_out = replay_out.decode("utf-8", errors="replace")
        if isinstance(replay_err, bytes):
            replay_err = replay_err.decode("utf-8", errors="replace")
    replay_stdout.write_text(replay_out, encoding="utf-8", newline="\n")
    replay_stderr.write_text(replay_err, encoding="utf-8", newline="\n")
    replay = {
        "schema": "elkies28.localized-residual-row-batch-four.replay-receipt.v1",
        "command": replay_command,
        "displayCommand": ("python -B research/elkies28-rank/generation/"
                           "residual-row-batch-four/generate.py --check"),
        "workingDirectory": str(ROOT),
        "startedUtc": started_utc,
        "endedUtc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "elapsedSeconds": time.perf_counter() - started,
        "wallLimitSeconds": 120,
        "timedOut": timed_out,
        "returnCode": replay_rc,
        "sourceSha256Before": replay_before,
        "sourceSha256After": sha(SOURCE),
        "sourceUnchangedDuringReplay": replay_before == sha(SOURCE),
        "stdoutSha256": sha(replay_stdout),
        "stderrSha256": sha(replay_stderr),
    }
    replay_result_path.write_text(json.dumps(replay, indent=2) + "\n", encoding="utf-8")
    replay_ok = replay_rc == 0 and not timed_out and replay["sourceUnchangedDuringReplay"]

    paths = [SOURCE, HERE, OUT / "run_lean.py", OUT / "targets.json", OUT / "validation.json",
             HERE.with_name("summarize.py"), OLEAN, ILEAN, replay_stdout, replay_stderr,
             replay_result_path, OUT / "discover.py", OUT / "discovery.json",
             OUT / "accepted.json", HERE.with_name("replay_discovery.py"),
             discovery_replay_path, OUT / "discovery-replay.stdout.log",
             OUT / "discovery-replay.stderr.log"]
    for attempt in attempts:
        number = attempt["attempt"]
        paths += [OUT / f"attempt{number}.result.json", OUT / f"attempt{number}.stdout.log",
                  OUT / f"attempt{number}.stderr.log"]
    hashes = {path.relative_to(ROOT).as_posix(): file_info(path) for path in paths}
    status = ("compiled-and-audited" if compiled and replay_ok and discovery_ok else
              "compiled-but-audit-failed" if compiled else
              "attempted-failed" if attempts else "not-compiled")
    data = {
        "schema": "elkies28.localized-residual-row-batch-four.result.v1",
        "status": status,
        "scope": "four nonscalar local-relation components only; not an Elkies28 rank or generation theorem",
        "sourceMatchesLatestSuccessfulReceipt": compiled,
        "all twelve results exactly axiom-audited": theorem_audit,
        "requestedResults": results,
        "attempts": attempts,
        "wholeFileAttemptLimit": 2,
        "wholeFileAttemptsConsumed": len(attempts),
        "recordsValidation": validation["independentRecordChecks"],
        "allAlgebraicNormSigns": validation["allAlgebraicNormSignsReplayed"],
        "externalDataSource": validation["actualSelectedRecordSource"],
        "externalDataDistinctFromLeanProof": True,
        "boundedDiscovery": {
            "literalSlotRange": [31, 63], "literalSlotCount": 33,
            "candidateOutcomes": discovery["outcomes"],
            "retainedTriples": discovery["retainedTriples"],
            "extraViableButNotInProof": discovery["viableTriplesAll"][4:],
        },
        "discoveryReplay": discovery_replay,
        "replay": replay,
        "hashes": hashes,
        "replayCommand": replay["displayCommand"],
        "compilerCommand": latest["displayCommand"] if latest else None,
        "remainingMathematicalFailure": None if compiled else "whole-file Lean proof did not pass audit",
    }
    (OUT / "report.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    lines = [f"# Residual row batch four: {status}", "",
             "Scope: four nonscalar local-relation components only, not the open exact-rank or generation theorem.",
             "The bounded external `discovery.json`/`accepted.json` records are replay data only, not imported Lean proofs.",
             "Literal slots 31 through 63 were inspected (32 new after the required row 31). "
             "Exactly the retained triples `(31,70298,83449)`, `(34,56179,83452)`, "
             "`(35,38939,83453)`, `(36,124919,83454)` are in this proof.", "",
             f"Bounded-discovery replay RC: `{discovery_replay['returnCode']}`; artifacts unchanged: "
             f"`{str(discovery_replay['artifactsUnchanged']).lower()}`.", "",
             "| attempt | elapsed seconds | return code | timed out | source hash matches current | OLean hash |",
             "|---:|---:|---:|:---:|:---:|---|"]
    for x in attempts:
        lines.append(f"| {x['attempt']} | {x['elapsedSeconds']:.3f} | {x['returnCode']} | "
                     f"{str(x['timedOut']).lower()} | {str(x['sourceSha256After'] == current_hash).lower()} | "
                     f"`{x['oleanSha256']}` |")
    lines += ["", "All four algebraic norms and signs were independently replayed: " +
              ", ".join(f"{source}: sign {sign:+d}" for source, sign in
                        validation["allAlgebraicNormSignsReplayed"].items()) + ".",
              "For each row, both direct and transported relations use exactly",
              "`[propext, Classical.choice, Quot.sound]`; each literal certifiedRow bridge uses exactly",
              "`[propext, Quot.sound]`.  These sets were checked against both the compiler's",
              "`assert_axioms_only` and `#print axioms` output, not inferred from source text.", "",
              f"Whole-file attempts used: {len(attempts)} of at most 2; each limit 720 seconds.",
              f"Deterministic replay RC: `{replay_rc}` (limit 120 seconds; timeout: `{str(timed_out).lower()}`).",
              f"Source SHA-256: `{current_hash}`.", "",
              f"OLean SHA-256: `{sha(OLEAN)}`.", f"ILean SHA-256: `{sha(ILEAN)}`.", "",
              "Deterministic input replay: `" + data["replayCommand"] + "`.", "",
              "Compiler: `" + str(data["compilerCommand"]) + "`.", "",
              "See `report.json`, `attempt1.result.json`, and `replay.result.json` for exact paths,",
              "return codes, input/artifact hashes, timing, and the twelve theorem-level audit records."]
    (OUT / "REPORT.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(json.dumps({"status": status, "attemptReturnCodes": [x["returnCode"] for x in attempts],
                      "sourceSha256": current_hash, "oleanSha256": sha(OLEAN),
                      "ileanSha256": sha(ILEAN), "replayReturnCode": replay_rc,
                      "resultsExactlyAudited": theorem_audit, "resultsAudited": len(results)}, indent=2))
    if status != "compiled-and-audited":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
