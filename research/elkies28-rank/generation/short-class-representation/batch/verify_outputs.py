#!/usr/bin/env python3
"""Independently audit one small batch; never consults GP exit alone."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

assert __debug__
HERE = Path(__file__).resolve().parent
INDICES = list(range(22))


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--slot", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    OUT = HERE / "out" / f"attempt{args.slot}"
    manifest_path = HERE / f"manifest-attempt{args.slot}.json"
    script_path = HERE / f"attempt{args.slot}.gp"
    result_path = OUT / "result.txt"
    stdout_path = OUT / "stdout.log"
    stderr_path = OUT / "stderr.log"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    script = script_path.read_text(encoding="utf-8")
    result_text = result_path.read_text(encoding="utf-8")
    result = dict(line.split("=", 1) for line in result_text.splitlines())
    stdout = stdout_path.read_text(encoding="utf-8")
    stderr = stderr_path.read_text(encoding="utf-8")
    summary = (OUT / "summary.txt").read_text(encoding="utf-8").strip()
    assert manifest["indices"] == INDICES
    assert summary == "BATCH_COMPLETE attempted=22 cleared=0 FINAL_SUCCESS_MARKER=23"
    assert result["SUMMARY"] == summary
    assert result["GP_BATCH_ATTEMPT"] == str(args.slot) and result["GP_BATCH_RC"] == "23"
    assert result["PYTHON_TIMEOUT"] == "0" and result["VERIFIED_COMPLETION"] == "1"
    assert result["ATTEMPTED_INDICES"] == ",".join(map(str, INDICES))
    assert result["CLEARED_INDICES"] == ""
    assert result["OUTCOME"] == "0/22 reduced ideals cleared"
    assert result["STDOUT_SHA256"] == digest(stdout_path)
    assert result["STDERR_SHA256"] == digest(stderr_path)
    assert "LOUD_FAILURE" not in stdout and "LOUD_FAILURE" not in stderr
    assert "***   Error" not in stdout and "***   Error" not in stderr
    assert stderr.count("Warning: new stack size") == 1
    assert stderr.count("Warning: new maximum stack size") == 1
    assert 'failcheck(s) = {print("LOUD_FAILURE=",s); quit(1);};' in script
    assert "abort(" not in script
    assert script.count("idealred(nf,[I") == 22
    assert script.count("idealfactor(nf,J") == 22
    assert script.count("idealfactorback(nf,F") == 22
    assert script.count("quit(23)") == 23  # 22 guarded early exits and one final exit

    status_hashes = {}
    reduced_norms = {}
    for i in INDICES:
        tag = f"{i:02d}"
        status_path = OUT / f"status-{tag}.txt"
        status = status_path.read_text(encoding="utf-8").strip()
        match = re.fullmatch(
            rf"index={i}; square_and_norm_verified=1; extended_idealred_identity=1; "
            r"factorback_equals_J=0; J_norm=([1-9][0-9]*)", status)
        assert match, (i, status)
        reduced_norms[str(i)] = int(match.group(1))
        status_hashes[f"status-{tag}.txt"] = digest(status_path)
        assert f"BATCH_ROW={i} STATUS=NOT_CLEARED\n" in stdout
        assert f"I{tag}=idealhnf(nf,z{tag},u{tag});" in script
        assert f"if(idealpow(nf,I{tag},2)!=idealhnf(nf,z{tag}),failcheck(\"I{tag} square mismatch\"));" in script
        expected_norm = manifest["rows"][i]["idealNorm_exact_square_root"]
        assert f"if(idealnorm(nf,I{tag})!={expected_norm},failcheck(\"I{tag} norm mismatch\"));" in script
        assert f"red{tag}=idealred(nf,[I{tag},1]);" in script
        assert f"if(idealmul(nf,J{tag},principalPart{tag})!=I{tag},failcheck(\"extended idealred identity mismatch {tag}\"));" in script
        assert f"F{tag}=idealfactor(nf,J{tag},200441);" in script
        assert f"cleared{tag}=(idealfactorback(nf,F{tag})==J{tag});" in script
        assert not (OUT / f"candidate-{tag}-J.gp").exists()
        assert not (OUT / f"candidate-{tag}-F.gp").exists()
        assert not (OUT / f"candidate-{tag}-principalPart.gp").exists()
    assert stdout.rstrip().endswith("BATCH_COMPLETE attempted=22 cleared=0 FINAL_SUCCESS_MARKER=23")
    assert len(stdout.splitlines()) == 25
    verification = {
        "level": "independent audit of external arithmetic output files; not a Lean proof",
        "attempt": args.slot,
        "gp_exit_marker": 23,
        "elapsed_ms": int(result["ELAPSED_MS"]),
        "attemptedIndices": INDICES,
        "clearedIndices": [],
        "outcome": "0/22 reduced ideals cleared",
        "finalSummary": summary,
        "all22SquareNormAndExtendedIdentityStatusesPresent": True,
        "all22FactorbackEqualityFalse": True,
        "candidateFilesPresent": False,
        "interpretation": "Bounded failure only; no nonmembership, nonprincipality, ordinaryPiModTwo surjectivity, or ordinary square-generation conclusion.",
        "reducedIdealNorms": reduced_norms,
        "sha256": {
            script_path.name: digest(script_path),
            manifest_path.name: digest(manifest_path),
            "command.json": digest(OUT / "command.json"),
            "stdout.log": digest(stdout_path),
            "stderr.log": digest(stderr_path),
            "summary.txt": digest(OUT / "summary.txt"),
            "result.txt": digest(result_path),
            "statusFiles": status_hashes,
        },
    }
    output_path = OUT / "verification.json"
    output_path.write_text(json.dumps(verification, indent=2, sort_keys=True) + "\n",
                           encoding="utf-8", newline="\n")
    print(json.dumps({k: verification[k] for k in
                      ("attempt", "gp_exit_marker", "elapsed_ms", "outcome",
                       "all22SquareNormAndExtendedIdentityStatusesPresent",
                       "all22FactorbackEqualityFalse", "candidateFilesPresent")}, indent=2))
    print(output_path)


if __name__ == "__main__":
    main()
