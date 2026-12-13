#!/usr/bin/env python3
"""Run the single lead-authorized corrected replay; never overwrites old files."""
from __future__ import annotations

import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import time

assert __debug__
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUT = HERE / "lead-replay"
GP_SCRIPT = HERE / "lead-replayed-residual-factor.gp"
PREPARATION = HERE / "lead-replay-preparation.json"
WSL_ROOT = "/mnt/d/Spaces/Lean/Elkies28-line1"
WSL_GP = WSL_ROOT + "/research/elkies28-rank/tools/pari-wsl/root/usr/bin/gp"
WSL_SCRIPT = WSL_ROOT + "/research/elkies28-rank/generation/short-class-residual-factor/lead-replayed-residual-factor.gp"
ADDRESS_LIMIT = 2147483648
ORACLE_TIMEOUT = 240
KILL_AFTER = 5
PARENT_TIMEOUT = 275
PINS = {
    ROOT / "research/elkies28-rank/generation/short-class-representation/attempt.gp":
        "f71470415cc1b62d51995c0271b2f90d1c14a209e5c2adac05304d7c20ffbeab",
    ROOT / "research/elkies28-rank/generation/short-class-representation/residual.json":
        "6a09f0e6fbf21e2c991050e455b0ff176d5e9188f9b09efcbe76729ac812c12b",
    ROOT / "research/elkies28-rank/generation/retained-cutoff-audit/retained-datum-labels.txt":
        "7b6361f43e282a138e2e8044a1c609d39053510eee36901d5b4aeec1ebf15ccd",
    ROOT / "research/elkies28-rank/generation/retained-cutoff-audit/retained-audit.json":
        "42775f749f3b52f666e4cb18aaa1c9ae7700f54338aebcca014062018a427351",
    ROOT / "research/elkies28-rank/generation/retained-cutoff-audit/source-hashes.json":
        "71d564686862be2f21b240a4f5a02fa14d0b5ff830b4eaada45e87efcda3174b",
    ROOT / "research/elkies28-rank/tools/pari-wsl/root/usr/bin/gp-2.17":
        "66e8dde557113d01e4172e2589672ce2303c4cac8d4f9a229243d2feea9439bf",
}


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def warning_and_error_audit(text: str):
    unexpected, expected = [], []
    for line in text.splitlines():
        if "***" in line:
            if ("Warning: new stack size =" in line or
                    "Warning: new maximum stack size =" in line):
                expected.append(line)
            else:
                unexpected.append(line)
        if "GP_FATAL_ERROR=" in line:
            unexpected.append(line)
    return expected, unexpected


def main():
    OUT.mkdir(exist_ok=True)
    occupied = [path.name for path in OUT.iterdir()]
    if occupied:
        print(json.dumps({"status": "REFUSED_LEAD_OUT_NOT_EMPTY", "paths": occupied}))
        return 126
    preparation = json.loads(PREPARATION.read_text(encoding="utf-8"))
    assert preparation["status"] == "PREPARED_NO_GP_PROCESS_LAUNCHED"
    assert sha256(GP_SCRIPT) == preparation["gpScriptSha256"]
    assert sha256(HERE / "lead-inspection-only.diff").isalnum()
    for name, expected in preparation["previousRejectedArtifactsPinnedReadOnly"].items():
        assert sha256(HERE / name) == expected, name
    for path, expected in PINS.items():
        assert sha256(path) == expected, path

    source = GP_SCRIPT.read_text(encoding="utf-8")
    original = (ROOT / preparation["sourceAttempt"]).read_text(encoding="utf-8")
    assert source.splitlines()[:46] == original.splitlines()[:46]
    assert source.count("F0=idealfactor(nf,R0);") == 1
    assert "idealfactor(nf,R0," not in source
    assert source.count("idealfactorback(nf,F0)") == 1
    assert "J=J" not in source
    for forbidden in ("bnfinit", "bnrinit", "bnfisprincipal", "idealred", "regulator"):
        assert forbidden not in source
    for line in source.splitlines()[46:]:
        if "write(" in line:
            assert "/lead-replay/" in line
    assert 'readstr("research/elkies28-rank/generation/short-class-residual-factor/retained-label-details.txt")' in source

    arguments = [
        "wsl.exe", "--cd", WSL_ROOT, "--",
        "prlimit", f"--as={ADDRESS_LIMIT}", "--",
        "/usr/bin/timeout", "--signal=TERM", f"--kill-after={KILL_AFTER}", str(ORACLE_TIMEOUT),
        WSL_GP, "-f", "-q", WSL_SCRIPT,
    ]
    command_record = {
        "arguments": arguments,
        "display": shlex.join(arguments),
        "windowsWorkingDirectory": str(ROOT),
        "wslWorkingDirectory": WSL_ROOT,
        "actualGpProcessesPerAttempt": 1,
        "attemptsPermitted": 1,
        "addressSpaceLimitBytes": ADDRESS_LIMIT,
        "externalOracleWallTimeoutSeconds": ORACLE_TIMEOUT,
        "externalKillAfterSeconds": KILL_AFTER,
        "parentBackupTimeoutSeconds": PARENT_TIMEOUT,
        "gpExecutableWSL": WSL_GP,
        "gpExecutableSha256": PINS[ROOT / "research/elkies28-rank/tools/pari-wsl/root/usr/bin/gp-2.17"],
        "gpScriptWSL": WSL_SCRIPT,
        "gpScriptSha256": preparation["gpScriptSha256"],
        "sourceAndProofHashPins": {
            str(path.relative_to(ROOT)).replace("\\", "/"): digest
            for path, digest in PINS.items()
        },
        "previousRejectedArtifactsPinnedReadOnly": preparation["previousRejectedArtifactsPinnedReadOnly"],
    }
    (OUT / "attempt.command.json").write_text(json.dumps(command_record, indent=2) + "\n")
    (OUT / "attempt.command.txt").write_text(command_record["display"] + "\n")
    started_record = {
        "status": "STARTING_SINGLE_AUTHORIZED_CORRECTED_REPLAY",
        "startedUtc": utc_now(),
        "command": command_record["display"],
        "literalPrefixAndInspectionOnlyDiffVerified": True,
        "sourceAndProofHashPinsVerified": True,
        "previousRejectedArtifactsVerifiedUnchanged": True,
    }
    (OUT / "attempt.started.json").write_text(json.dumps(started_record, indent=2) + "\n")

    stdout_path, stderr_path = OUT / "attempt.stdout.log", OUT / "attempt.stderr.log"
    parent_timed_out = False
    exception_text = None
    return_code = None
    started = time.monotonic()
    with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
        try:
            process = subprocess.Popen(
                arguments, cwd=ROOT, stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr,
                creationflags=subprocess.CREATE_NEW_PROCESS_GROUP if os.name == "nt" else 0)
            try:
                return_code = process.wait(timeout=PARENT_TIMEOUT)
            except subprocess.TimeoutExpired:
                parent_timed_out = True
                process.kill()
                return_code = process.wait()
        except Exception as exc:
            exception_text = repr(exc)
    wall_seconds = time.monotonic() - started

    stdout = stdout_path.read_text(encoding="utf-8", errors="replace")
    stderr = stderr_path.read_text(encoding="utf-8", errors="replace")
    expected_warnings, unexpected = warning_and_error_audit(stdout + "\n" + stderr)
    markers = {
        "literalFactorCallReturned": "DIRECT_LITERAL_R0_IDEALFACTOR_WITHOUT_LIMIT_RETURNED=1" in stdout,
        "factorbackR0": "FACTORBACK_EQUALS_LITERAL_R0=1" in stdout,
        "factorStructureOK": "FACTOR_STRUCTURE_OK=1" in stdout,
        "degreeOneSmall": "ALL_DEGREE_ONE_NORM_P_AT_MOST_1202629=1" in stdout,
        "retainedLabelsComplete": "ALL_ACTUAL_RETAINED_LABEL_HNF_IDENTITIES_FOUND=1" in stdout,
        "candidate": "CANDIDATE_EXTERNAL_EXACT_UNREPLAYED=1" in stdout,
        "incompleteFactorback": "INCOMPLETE_FACTORBACK_NO_CLASS_MEMBERSHIP_CONCLUSION=1" in stdout,
        "higherDegreeOrBigPrime": "COMPLETE_FACTORIZATION_HIGHER_DEGREE_OR_BIG_PRIME_NO_CANDIDATE=1" in stdout,
        "unknownRetainedLabel": "COMPLETE_FACTORIZATION_UNKNOWN_RETAINED_LABEL_NO_CANDIDATE=1" in stdout,
        "structureRejected": "COMPLETE_FACTORBACK_BUT_FACTOR_STRUCTURE_REJECTED=1" in stdout,
    }
    candidate_files = [
        "candidate-R0.gp", "candidate-I0.gp", "candidate-Pall.gp", "candidate-F0.gp",
        "candidate-factorRows0.gp", "candidate-labelRows0.gp",
    ]
    candidate_files_present = all((OUT / name).is_file() for name in candidate_files)
    complete_candidate_guards = (
        return_code == 23 and all(markers[key] for key in (
            "literalFactorCallReturned", "factorbackR0", "factorStructureOK",
            "degreeOneSmall", "retainedLabelsComplete", "candidate"))
        and candidate_files_present and not unexpected and not parent_timed_out
        and exception_text is None)

    if exception_text is not None:
        status = "REJECTED_RUN_LAUNCH_OR_PARENT_EXCEPTION"
    elif parent_timed_out:
        status = "INCOMPLETE_PARENT_275_SECOND_TIMEOUT_NO_CLASS_CONCLUSION"
    elif return_code == 124:
        status = "INCOMPLETE_EXTERNAL_240_SECOND_TIMEOUT_NO_CLASS_CONCLUSION"
    elif return_code in (137, 139, -9, -11, -15):
        status = "REJECTED_RUN_FATAL_SIGNAL_OR_KILL_NO_CLASS_CONCLUSION"
    elif unexpected:
        status = "REJECTED_RUN_GP_ERROR_OR_UNEXPECTED_WARNING"
    elif complete_candidate_guards:
        status = "CANDIDATE_EXTERNAL_EXACT_PENDING_INDEPENDENT_LEAD_REPLAY"
    elif return_code == 23:
        status = "REJECTED_RUN_EXIT_23_WITHOUT_COMPLETE_CANDIDATE_GUARDS"
    elif return_code == 24 and markers["incompleteFactorback"]:
        status = "INCOMPLETE_FACTORBACK_NO_CLASS_CONCLUSION"
    elif return_code == 25 and markers["higherDegreeOrBigPrime"]:
        status = "COMPLETE_FACTORIZATION_HIGHER_DEGREE_OR_BIG_PRIME_NO_CANDIDATE"
    elif return_code == 25 and markers["unknownRetainedLabel"]:
        status = "COMPLETE_FACTORIZATION_UNKNOWN_RETAINED_LABEL_NO_CANDIDATE"
    elif return_code == 25 and markers["structureRejected"]:
        status = "REJECTED_RUN_FACTOR_STRUCTURE"
    else:
        status = "REJECTED_RUN_NO_VALID_COMPLETION_RECEIPT"

    previous_unchanged = all(
        sha256(HERE / name) == expected
        for name, expected in preparation["previousRejectedArtifactsPinnedReadOnly"].items())
    result = {
        **command_record,
        "status": status,
        "postRunRawAndPerFactorReconciliation": "REQUIRED_BEFORE_ADOPTION",
        "startedUtc": started_record["startedUtc"],
        "finishedUtc": utc_now(),
        "exitCode": return_code,
        "runnerExitCode": return_code if return_code is not None else 125,
        "wallSeconds": wall_seconds,
        "parentTimedOut": parent_timed_out,
        "exception": exception_text,
        "stdout": "attempt.stdout.log",
        "stderr": "attempt.stderr.log",
        "stdoutSha256": sha256(stdout_path),
        "stderrSha256": sha256(stderr_path),
        "expectedStackWarnings": expected_warnings,
        "unexpectedGPWarningsOrErrors": unexpected,
        "markers": markers,
        "factorbackMarkerEqualsLiteralR0": markers["factorbackR0"] if markers["literalFactorCallReturned"] else None,
        "candidateFilesPresent": candidate_files_present,
        "completeCandidateGuards": complete_candidate_guards,
        "previousRejectedArtifactsUnchangedAfterRun": previous_unchanged,
        "mathematicalLevel": "pending independent raw/per-factor reconciliation; no class-membership conclusion",
        "prohibitedConclusions": [
            "ordinaryPiModTwo surjectivity", "delta=0", "rank=28", "pmax Lean theorem",
            "nonprincipality", "nonmembership", "universal retained generation bound"],
    }
    (OUT / "attempt.result.json").write_text(json.dumps(result, indent=2) + "\n")
    hashes = {}
    for path in (GP_SCRIPT, PREPARATION, HERE / "lead-inspection-only.diff",
                 HERE / "lead_prepare.py", Path(__file__).resolve()):
        hashes[path.name] = sha256(path)
    for path in sorted(OUT.iterdir()):
        if path.is_file():
            hashes["lead-replay/" + path.name] = sha256(path)
    (OUT / "artifact-hashes.json").write_text(json.dumps(hashes, indent=2) + "\n")
    print(json.dumps(result, indent=2))
    return result["runnerExitCode"]


if __name__ == "__main__":
    raise SystemExit(main())
