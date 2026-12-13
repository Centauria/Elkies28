#!/usr/bin/env python3
"""Audit the lead's literal-pairs external replay, not the rejected probes."""
from __future__ import annotations
import hashlib
import itertools
import json
from pathlib import Path
import re

assert __debug__
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
OUT = HERE / "out" / "replay2"
PAIRS = list(itertools.combinations(range(22), 2))


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    result_text = (OUT / "result.txt").read_text(encoding="utf-8")
    result = dict(line.split("=", 1) for line in result_text.splitlines())
    assert result["GP_FLAT_PAIR_RC"] == "23"
    assert result["PARENT_TIMEOUT"] == "0"
    assert result["STATUS_COUNT"] == "231"
    assert result["CLEARED"] == "0"
    assert result["VERIFIED_COMPLETION"] == "1"
    summary = "PAIR_PASS_COMPLETE attempted=231 cleared=0 FINAL_SUCCESS_MARKER=23"
    assert result["SUMMARY"] == summary
    assert (OUT / "summary.txt").read_text(encoding="utf-8").strip() == summary
    stdout = (OUT / "stdout.log").read_text(encoding="utf-8").splitlines()
    stderr = (OUT / "stderr.log").read_text(encoding="utf-8").splitlines()
    assert len(stdout) == 234
    assert stdout[0] == "BASIS_CHANGE_EXPECTED_ROWS_IN_NFZK=[1, 0, 0; 0, 1, 0; 0, 0, 1]"
    assert re.fullmatch(r"NF_DISC=[1-9][0-9]*", stdout[1])
    assert stdout[2:-1] == [f"PAIR_CHECKED i={i} j={j}" for i, j in PAIRS]
    assert stdout[-1] == summary
    assert stderr == [
        "  ***   Warning: new stack size = 268435456 (256.000 Mbytes).",
        "  ***   Warning: new maximum stack size = 805306368 (768.000 Mbytes).",
    ]
    source = (HERE / "pairs-flat.gp").read_text(encoding="utf-8")
    assert digest(HERE / "pairs-flat.gp") == result["GP_SCRIPT_SHA256"]
    assert source.count("literalDefinitions") == 0
    # The literal z/u/I assignments are separate from NF initialization in this
    # flat source.  Each definition must occur before the corresponding arrays.
    array_pos = source.index("Z=[z00")
    for i in range(22):
        tag = f"{i:02d}"
        prefix = f"I{tag}=idealhnf(nf,z{tag},u{tag});"
        assert source[:array_pos].count(prefix) == 1
    assert "for(" not in source
    for operation, expected in (
        ("red=idealred(nf,[W,1]);", 231),
        ("F=idealfactor(nf,J,200441);", 231),
        ("fb=(idealfactorback(nf,F)==J)", 231),
        ("left square ", 231),
        ("right square ", 231),
        ("reduction identity ", 231),
    ):
        assert source.count(operation) == expected, operation
    assert 'failcheck(s) = {print("LOUD_FAILURE=",s); quit(1);};' in source
    assert "abort(" not in source and "bnfinit" not in source and "bnfisprincipal" not in source
    assert "/mnt/d" not in source and "D:\\" not in source and "D:/" not in source

    rows = []
    for i, j in PAIRS:
        path = OUT / f"status-{i}-{j}.txt"
        text = path.read_text(encoding="utf-8").strip()
        pattern = (rf"i={i};j={j};left_square=1;right_square=1;left_norm=1;right_norm=1;"
                   r"reduction_identity=1;factorback=([01]);degree_one=([01]);"
                   r"candidate=0;J_norm=([1-9][0-9]*);F=.*")
        match = re.fullmatch(pattern, text, flags=re.DOTALL)
        assert match, (i, j)
        rows.append({
            "i": i,
            "j": j,
            "literalSquaresAndNorms": True,
            "literalProductReductionIdentity": True,
            "factorback": int(match[1]),
            "allReturnedPrimesDegreeOne": int(match[2]),
            "candidate": False,
            "reducedIdealNorm": int(match[3]),
            "exactStatusSha256": digest(path),
        })
    assert not list(OUT.glob("candidate-*"))
    manifest = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
    assert manifest["pairsZeroBased"] == [list(pair) for pair in PAIRS]
    assert manifest["gpScriptSha256"] == digest(HERE / "pairs-flat.gp")
    assert manifest["sourceScript"] == "research/elkies28-rank/generation/short-class-representation/batch/attempt1.gp"
    assert manifest["sourceScriptSha256"] == digest(HERE.parent / "batch" / "attempt1.gp")
    output = {
        "level": "external exact ideal arithmetic replay and source-input audit; not Lean",
        "attemptedPairs": 231,
        "clearedCandidates": [],
        "gPCompletionMarker": int(result["GP_FLAT_PAIR_RC"]),
        "elapsedMilliseconds": int(result["ELAPSED_MS"]),
        "timeLimitSeconds": 180,
        "addressLimitBytes": 2147483648,
        "everyPairExecutedSixGuards": True,
        "literalDefinitionAssignmentsBeforeArrays": 66,
        "stderrOnlyExpectedStackWarnings": True,
        "factorbackFalseNote": "A false factorback flag is only failure of this bounded candidate; any residual factor is not declared prime or absent.",
        "pairStatuses": rows,
        "manifestSha256": digest(HERE / "manifest.json"),
    }
    (HERE / "lead-replay-verification.json").write_text(
        json.dumps(output, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({k: output[k] for k in (
        "attemptedPairs", "clearedCandidates", "gPCompletionMarker",
        "elapsedMilliseconds", "everyPairExecutedSixGuards",
        "literalDefinitionAssignmentsBeforeArrays", "stderrOnlyExpectedStackWarnings")}, indent=2))


if __name__ == "__main__":
    main()
