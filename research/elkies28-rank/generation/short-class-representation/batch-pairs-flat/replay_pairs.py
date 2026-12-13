#!/usr/bin/env python3
"""One flat, guarded replay of short-ideal products. External discovery only.

The source is the audited single-ideal batch.  All 231 pairs are emitted as
straight-line GP code, avoiding the earlier nested-loop parser failures.
A candidate is accepted only after exact ideal-reduction and factor-back checks
and explicit nonzero-degree-one-prime tests for every returned prime factor.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
import time

assert __debug__
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
SOURCE = HERE.parent / "batch" / "attempt1.gp"
SOURCE_MANIFEST = HERE.parent / "batch" / "manifest-attempt1.json"
MANIFEST = HERE / "manifest.json"
GP_SOURCE = HERE / "pairs-flat.gp"
OUT = HERE / "out" / "replay2"
GP = ROOT / "research" / "elkies28-rank" / "tools" / "pari-wsl" / "root" / "usr" / "bin" / "gp"
PAIRS = list(itertools.combinations(range(22), 2))


def wsl_path(path: Path) -> str:
    resolved = path.resolve()
    return "/mnt/" + resolved.drive[0].lower() + resolved.as_posix()[2:]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    text = SOURCE.read_text(encoding="utf-8")
    prefix = text.split("attemptedCount=0; clearedCount=0;", 1)[0]
    # Definitions occur AFTER the batch counter in the source script. Copy only
    # their actual z,u,I assignments, not the earlier red/factor operations.
    literalDefinitions = [line for line in text.splitlines()
                          if re.fullmatch(r"[zuI]\d\d=.*;", line)]
    assert len(literalDefinitions) == 66
    for index in range(22):
        tag = f"{index:02d}"
        assert literalDefinitions[3 * index:3 * index + 3] == [
            next(line for line in literalDefinitions if line.startswith(f"z{tag}=")),
            next(line for line in literalDefinitions if line.startswith(f"u{tag}=")),
            f"I{tag}=idealhnf(nf,z{tag},u{tag});",
        ]
    assert prefix.count("if(poldisc(h)!=c1^2*dfield") == 1
    assert prefix.count("if(nf.disc!=dfield") == 1
    assert prefix.count("if(B0!=matid(3)") == 1
    assert 'failcheck(s) = {print("LOUD_FAILURE=",s); quit(1);};' in prefix
    norms = {}
    for match in re.finditer(r'if\(idealnorm\(nf,I(\d\d)\)!=(\d+),failcheck\("I\1 norm mismatch"\)\);', text):
        norms[int(match.group(1))] = int(match.group(2))
    assert sorted(norms) == list(range(22))
    source_manifest = json.loads(SOURCE_MANIFEST.read_text(encoding="utf-8"))
    assert source_manifest["slot"] == 1 and source_manifest["indices"] == list(range(22))
    for relative in ("proof/K28Cubic.lean", "proof/K28EtaGenerator.lean",
                     "proof/K28ActualTwoTorsionShort.lean"):
        assert source_manifest["sourceSha256"][relative] == sha256(ROOT / relative)
    assert [row["idealNorm_exact_square_root"] for row in source_manifest["rows"]] == [norms[i] for i in range(22)]
    assert GP.is_file()
    assert not OUT.exists(), "refusing to overwrite the replay output"
    OUT.mkdir(parents=True)
    out_rel = OUT.relative_to(ROOT).as_posix()
    lines = [prefix, *literalDefinitions,
             "Z=[" + ",".join(f"z{i:02d}" for i in range(22)) + "];",
             "Is=[" + ",".join(f"I{i:02d}" for i in range(22)) + "];",
             "Norms=[" + ",".join(str(norms[i]) for i in range(22)) + "];",
             "attemptedCount=0; clearedCount=0;"]
    for i, j in PAIRS:
        tag = f"{i}-{j}"
        a, b = i + 1, j + 1
        # Each W is the actual product of the literal I_i and I_j. Candidate
        # degree-one factors still owe real Datum/keep prime semantics.
        lines.extend([
            f"if(idealpow(nf,Is[{a}],2)!=idealhnf(nf,Z[{a}]),failcheck(\"left square {tag}\"));",
            f"if(idealpow(nf,Is[{b}],2)!=idealhnf(nf,Z[{b}]),failcheck(\"right square {tag}\"));",
            f"if(idealnorm(nf,Is[{a}])!=Norms[{a}],failcheck(\"left norm {tag}\"));",
            f"if(idealnorm(nf,Is[{b}])!=Norms[{b}],failcheck(\"right norm {tag}\"));",
            f"W=idealmul(nf,Is[{a}],Is[{b}]); red=idealred(nf,[W,1]);",
            "J=idealhnf(nf,red[1]); alpha=red[2];",
            f"if(idealmul(nf,J,alpha)!=W,failcheck(\"reduction identity {tag}\"));",
            "F=idealfactor(nf,J,200441); fb=(idealfactorback(nf,F)==J);",
            "nF=matsize(F)[1];",
            "degreeOne=(if(nF==0,1,vecprod(vector(nF,k,if(F[k,1][4]==1 && idealnorm(nf,F[k,1])==F[k,1][1] && isprime(F[k,1][1]),1,0)))==1));",
            "cleared=(fb && degreeOne); attemptedCount=attemptedCount+1;",
            f'write("{out_rel}/status-{tag}.txt",Str("i={i};j={j};left_square=1;right_square=1;left_norm=1;right_norm=1;reduction_identity=1;factorback=",fb,";degree_one=",degreeOne,";candidate=",cleared,";J_norm=",idealnorm(nf,J),";F=",F));',
            f"if(cleared,write(\"{out_rel}/candidate-J.gp\",Str(\"J=\",J)));",
            f"if(cleared,write(\"{out_rel}/candidate-F.gp\",Str(\"F=\",F)));",
            f"if(cleared,write(\"{out_rel}/candidate-alpha.gp\",Str(\"alpha=\",alpha)));",
            f"if(cleared,write(\"{out_rel}/candidate-W.gp\",Str(\"W=\",W)));",
            f"if(cleared,write(\"{out_rel}/candidate-left.gp\",Str(\"I_left=Is[{a}]\")));",
            f"if(cleared,write(\"{out_rel}/candidate-right.gp\",Str(\"I_right=Is[{b}]\")));",
            f'if(cleared,write("{out_rel}/candidate-pair.txt","i={i};j={j}"));',
            f'if(cleared,write("{out_rel}/summary.txt",Str("PAIR_PASS_CANDIDATE attempted=",attemptedCount," cleared=1 candidate_i={i} candidate_j={j} FINAL_SUCCESS_MARKER=23")));',
            "if(cleared,print(\"PAIR_CLEARED i=" + str(i) + " j=" + str(j) + "\"));",
            "if(cleared,quit(23));",
            f"print(\"PAIR_CHECKED i={i} j={j}\");",
        ])
    lines.extend([
        'if(attemptedCount!=231,failcheck("incomplete pair traversal"));',
        f'write("{out_rel}/summary.txt",Str("PAIR_PASS_COMPLETE attempted=",attemptedCount," cleared=",clearedCount," FINAL_SUCCESS_MARKER=23"));',
        'print("PAIR_PASS_COMPLETE attempted=",attemptedCount," cleared=",clearedCount," FINAL_SUCCESS_MARKER=23");',
        'quit(23);',
    ])
    # These are syntax/semantic requirements, not assertions of arithmetic.
    script = "\n".join(lines) + "\n"
    GP_SOURCE.write_text(script, encoding="utf-8", newline="\n")
    assert script.count("red=idealred(nf,[W,1]);") == 231
    assert script.count("F=idealfactor(nf,J,200441);") == 231
    assert script.count("fb=(idealfactorback(nf,F)==J)") == 231
    for bad in ("for(", "bnfinit", "bnfisprincipal", "idealfromgens", "abort(", "/mnt/d", "D:\\", "D:/"):
        assert bad not in script, bad
    MANIFEST.write_text(json.dumps({
        "level": "external exact discovery; not Lean or a generation proof",
        "pairsZeroBased": [list(pair) for pair in PAIRS],
        "sourceScript": SOURCE.relative_to(ROOT).as_posix(),
        "sourceScriptSha256": sha256(SOURCE),
        "sourceManifestSha256": sha256(SOURCE_MANIFEST),
        "gpScriptSha256": sha256(GP_SOURCE),
        "acceptedSemantics": "For every tested pair: literal I_i^2=(z_i), I_j^2=(z_j), known norms, W=I_i*I_j, J*alpha=W, factorback F=J, each factor p has f=1, idealnorm=p, isprime(p).",
        "negativeSemantics": "Bounded failure only, never nonmembership or nonprincipality.",
        "timeLimitSeconds": 180,
        "addressLimitBytes": 2147483648,
    }, indent=2) + "\n", encoding="utf-8", newline="\n")
    command = ["wsl.exe", "--", "prlimit", "--as=2147483648", "--",
               "/usr/bin/timeout", "--signal=TERM", "--kill-after=5", "180",
               wsl_path(GP), "-f", "-q", wsl_path(GP_SOURCE)]
    started = time.monotonic()
    with (OUT / "stdout.log").open("x", encoding="utf-8", newline="\n") as stdout, \
            (OUT / "stderr.log").open("x", encoding="utf-8", newline="\n") as stderr:
        try:
            process = subprocess.run(command, cwd=ROOT, stdout=stdout, stderr=stderr,
                                     timeout=200, check=False)
            rc, timed_out = process.returncode, False
        except subprocess.TimeoutExpired as exc:
            rc, timed_out = "PARENT_TIMEOUT", True
            stderr.write(str(exc))
    elapsed_ms = round((time.monotonic() - started) * 1000)
    statuses = []
    for index, pair in enumerate(PAIRS):
        i, j = pair
        path = OUT / f"status-{i}-{j}.txt"
        if not path.is_file():
            break
        status = path.read_text(encoding="utf-8").strip()
        pattern = (rf"i={i};j={j};left_square=1;right_square=1;left_norm=1;right_norm=1;"
                   r"reduction_identity=1;factorback=([01]);degree_one=([01]);"
                   r"candidate=([01]);J_norm=([1-9][0-9]*);F=")
        match = re.fullmatch(pattern + "(?:.|\n)+", status)
        assert match, (index, status)
        fb, degree, candidate = map(int, match.groups()[:3])
        assert candidate == 0 or (fb == 1 and degree == 1)
        statuses.append((index, pair, candidate, status))
    cleared = [(index, pair) for index, pair, candidate, _ in statuses if candidate == 1]
    summary_path = OUT / "summary.txt"
    summary = summary_path.read_text(encoding="utf-8").strip() if summary_path.is_file() else ""
    stdout = (OUT / "stdout.log").read_text(encoding="utf-8")
    stderr_text = (OUT / "stderr.log").read_text(encoding="utf-8")
    stderr_lines = [line.strip() for line in stderr_text.splitlines() if line.strip()]
    expected_stderr = [
        "***   Warning: new stack size = 268435456 (256.000 Mbytes).",
        "***   Warning: new maximum stack size = 805306368 (768.000 Mbytes).",
    ]
    arithmetic_errors = (any(s in stdout for s in ("LOUD_FAILURE", "***", "syntax error"))
                         or stderr_lines != expected_stderr)
    valid = (not timed_out and rc == 23 and not arithmetic_errors)
    if len(cleared) == 1:
        valid &= (summary == f"PAIR_PASS_CANDIDATE attempted={cleared[0][0]+1} cleared=1 candidate_i={cleared[0][1][0]} candidate_j={cleared[0][1][1]} FINAL_SUCCESS_MARKER=23"
                  and len(statuses) == cleared[0][0] + 1)
    else:
        valid &= (not cleared and len(statuses) == 231
                  and summary == "PAIR_PASS_COMPLETE attempted=231 cleared=0 FINAL_SUCCESS_MARKER=23")
    receipt = [f"GP_FLAT_PAIR_RC={rc}", f"ELAPSED_MS={elapsed_ms}", f"PARENT_TIMEOUT={int(timed_out)}",
               f"STATUS_COUNT={len(statuses)}", f"CLEARED={len(cleared)}", f"VERIFIED_COMPLETION={int(bool(valid))}",
               f"SUMMARY={summary or 'MISSING'}", f"GP_SCRIPT_SHA256={sha256(GP_SOURCE)}"]
    (OUT / "result.txt").write_text("\n".join(receipt) + "\n", encoding="utf-8")
    print("\n".join(receipt))
    if not valid:
        print("INVALID_OR_INCOMPLETE: no negative or candidate arithmetic conclusion")
        raise SystemExit(1)
    if cleared:
        print("GUARDED_CANDIDATE_REQUIRES_RAW_DATUM_KEEP_MAPPING_AND_LEAN", cleared)
    else:
        print("BOUNDED_NEGATIVE_ONLY_231_PAIRS")


if __name__ == "__main__":
    main()
