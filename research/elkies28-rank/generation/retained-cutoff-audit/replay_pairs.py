#!/usr/bin/env python3
"""Generate and run ONE guarded literal 231-pair GP replay at the audited cutoff.

External exact discovery only.  A GP exit 23 is never sufficient: this driver
requires every per-pair guard, factorback, and explicit completion record.  A
candidate additionally requires exact ideal equality with a retained Datum prime
and serializes raw/retained coordinates, roots, and exponents.  Special columns
without Datum roots are not silently identified by rational prime alone.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
import time

assert __debug__
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SRC = HERE.parent / "short-class-representation" / "batch" / "attempt1.gp"
SRC_MANIFEST = SRC.with_name("manifest-attempt1.json")
GP = ROOT / "research" / "elkies28-rank" / "tools" / "pari-wsl" / "root" / "usr" / "bin" / "gp"
AUDIT = HERE / "retained-audit.json"
LABELS = HERE / "retained-datum-labels.txt"
GP_SOURCE = HERE / "pairs-retained-cutoff.gp"
OUT = HERE / "out" / "replay1"
PAIRS = list(itertools.combinations(range(22), 2))
sys.path.insert(0, str(HERE))
from audit_retained import packed_table, root_module  # noqa: E402


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def wsl_path(path: Path) -> str:
    resolved = path.resolve()
    return "/mnt/" + resolved.drive[0].lower() + resolved.as_posix()[2:]


def load_labels(cutoff: int):
    keep = packed_table("keepCodePage", 92638)
    labels = []
    seen_raw = set()
    seen_retained = set()
    with LABELS.open(encoding="utf-8") as stream:
        for line_number, line in enumerate(stream, 1):
            match = re.fullmatch(r"\[(\d+),(\d+),(\d+),(\d+)\]\n?", line)
            assert match, (line_number, line)
            p, t, raw, retained = map(int, match.groups())
            assert p < cutoff and 0 <= t < p and keep[retained] == raw
            assert raw not in seen_raw and retained not in seen_retained
            seen_raw.add(raw)
            seen_retained.add(retained)
            labels.append((p, t, raw, retained))
    assert len(labels) == 92621, len(labels)
    assert min(seen_raw) == 15
    return labels


def materialize_candidate(pair, labels_json, exponent_rows):
    """Resolve candidate labels to their exact rawData and Datum declarations."""
    cache = {}
    enriched = []
    for row in exponent_rows:
        p, t, raw, retained, exponent = row
        leaf, position = divmod(raw, 200)
        raw_path = ROOT / "proof" / "raw" / f"K28C{leaf:03d}.lean"
        with raw_path.open(encoding="utf-8") as stream:
            body = False
            entries = []
            for line in stream:
                stripped = line.strip().rstrip(",")
                if stripped == "def rawData : List Column := [":
                    body = True
                elif body and stripped == "]":
                    body = False
                elif body and stripped:
                    entries.append(stripped)
        match = re.fullmatch(
            r"Elkies28\.K28Column\.ofDatum Elkies28\.(K28[A-Z]\d{3})\.datum(\d{3})",
            entries[position])
        assert match, (raw, entries[position])
        module, number = match[1], int(match[2])
        if module not in cache:
            cache[module] = root_module(module)[0]
        datum = cache[module][number]
        assert datum["raw"] == raw and datum["p"] == p and datum["translatedRoot"] == t
        enriched.append({
            "genuineRetainedRawCoordinate": raw,
            "retainedCoordinate": retained,
            "actualDatum": datum["datum"],
            "datumSource": datum["source"],
            "rawLeaf": f"proof/raw/K28C{leaf:03d}.lean",
            "rationalPrimeBelow": p,
            "degreeOneAbsNorm": p,
            "translatedRoot": t,
            "rawRoot": datum["rawRoot"],
            "exactIdealExponent": exponent,
            "primeIdentityCheckedInSameGPProcess": True,
            "rootAndModelArithmeticCheckedAgain": True,
        })
    i, j = pair
    path = OUT / f"candidate-labels-{i}-{j}.json"
    path.write_text(json.dumps({"pairZeroBased": [i, j], "labels": enriched}, indent=2) + "\n",
                    encoding="utf-8")
    return path


def main():
    assert sys.argv[1:] in (["--generate-only"], ["--run"]), sys.argv[1:]
    generate_only = sys.argv[1:] == ["--generate-only"]
    audit = json.loads(AUDIT.read_text(encoding="utf-8"))
    cutoff = audit["strictIdealFactorLimitForAllRetainedPrimes"]
    assert audit["status"] == "LITERAL_RETAINED_MAX_OBTAINED"
    assert cutoff == audit["retainedBelowMaximum"] + 1 == 1202630
    assert audit["retainedDatumDegreeOneAbsNormMaximum"] == audit["retainedBelowMaximum"]
    assert audit["retainedDatumRows"] == 92621 and audit["retainedSpecialRows"] == 17
    assert audit["retainedSpecialBelowMaximum"] <= audit["retainedBelowMaximum"]
    assert audit["maximumRawCoordinateCount"] == 3
    assert audit["auditScriptSha256"] == sha256(HERE / "audit_retained.py")
    assert len(load_labels(cutoff)) == 92621
    text = SRC.read_text(encoding="utf-8")
    prefix = text.split("attemptedCount=0; clearedCount=0;", 1)[0].replace(
        "One idealred and one idealfactor(...,200441) per attempted ideal; no BNF/GRH.",
        "At most one idealred and one idealfactor(...,genuineLimit) per pair; no BNF/GRH.")
    literal_definitions = [line for line in text.splitlines()
                           if re.fullmatch(r"[zuI]\d\d=.*;", line)]
    assert len(literal_definitions) == 66
    for index in range(22):
        tag = f"{index:02d}"
        assert literal_definitions[3 * index:3 * index + 3] == [
            next(line for line in literal_definitions if line.startswith(f"z{tag}=")),
            next(line for line in literal_definitions if line.startswith(f"u{tag}=")),
            f"I{tag}=idealhnf(nf,z{tag},u{tag});",
        ]
    assert prefix.count("if(poldisc(h)!=c1^2*dfield") == 1
    assert prefix.count("if(nf.disc!=dfield") == 1
    assert prefix.count("if(B0!=matid(3)") == 1
    assert 'failcheck(s) = {print("LOUD_FAILURE=",s); quit(1);};' in prefix
    norms = {}
    for match in re.finditer(r'if\(idealnorm\(nf,I(\d\d)\)!=(\d+),failcheck\("I\1 norm mismatch"\)\);', text):
        norms[int(match[1])] = int(match[2])
    assert sorted(norms) == list(range(22))
    source_manifest = json.loads(SRC_MANIFEST.read_text(encoding="utf-8"))
    assert source_manifest["slot"] == 1 and source_manifest["indices"] == list(range(22))
    for relative in ("proof/K28Cubic.lean", "proof/K28EtaGenerator.lean",
                     "proof/K28ActualTwoTorsionShort.lean"):
        assert source_manifest["sourceSha256"][relative] == sha256(ROOT / relative)
    assert [row["idealNorm_exact_square_root"] for row in source_manifest["rows"]] == [norms[i] for i in range(22)]
    assert GP.is_file(), GP
    if generate_only:
        assert not OUT.exists() or (OUT.is_dir() and not list(OUT.iterdir())), "refusing to overwrite prepared replay output"
    else:
        assert OUT.is_dir() and {p.name for p in OUT.iterdir()} == {"command.json"}, OUT
    OUT.mkdir(parents=True, exist_ok=True)
    out_rel = OUT.relative_to(ROOT).as_posix()
    labels_rel = LABELS.relative_to(ROOT).as_posix()
    lookup = f"""/% Exact retained Datum lookup; linear scan only on factorback-complete ideals. %/
LabelTexts=readstr(\"{labels_rel}\");
if(#LabelTexts!=92621,failcheck(\"retained Datum label count\"));
lookup(P,e) = {{
  my(answer=[P[1],0,0,0,e],v);
  for(ii=1,#LabelTexts,
    v=eval(LabelTexts[ii]);
    if(v[1]==P[1] && idealhnf(nf,P)==idealhnf(nf,v[1],x-v[2]),
      answer=[v[1],v[2],v[3],v[4],e]; break));
  answer
}};
"""
    # GP comments are backslash-backslash, not the percent form.  Generate the
    # lookup separately so no accidental placeholder or undefined variable stays.
    lookup = lookup.replace("/% Exact retained Datum lookup; linear scan only on factorback-complete ideals. %/\n", "")
    lines = [prefix, lookup, *literal_definitions,
             "Z=[" + ",".join(f"z{i:02d}" for i in range(22)) + "];",
             "Is=[" + ",".join(f"I{i:02d}" for i in range(22)) + "];",
             "Norms=[" + ",".join(str(norms[i]) for i in range(22)) + "];",
             "attemptedCount=0; clearedCount=0; labelsCheckedCount=0;"]
    for i, j in PAIRS:
        tag = f"{i}-{j}"
        a, b = i + 1, j + 1
        lines.extend([
            f"if(idealpow(nf,Is[{a}],2)!=idealhnf(nf,Z[{a}]),failcheck(\"left square {tag}\"));",
            f"if(idealpow(nf,Is[{b}],2)!=idealhnf(nf,Z[{b}]),failcheck(\"right square {tag}\"));",
            f"if(idealnorm(nf,Is[{a}])!=Norms[{a}],failcheck(\"left norm {tag}\"));",
            f"if(idealnorm(nf,Is[{b}])!=Norms[{b}],failcheck(\"right norm {tag}\"));",
            f"W=idealmul(nf,Is[{a}],Is[{b}]); red=idealred(nf,[W,1]);",
            "J=idealhnf(nf,red[1]); alpha=red[2];",
            f"if(idealmul(nf,J,alpha)!=W,failcheck(\"reduction identity {tag}\"));",
            f"F=idealfactor(nf,J,{cutoff}); fb=(idealfactorback(nf,F)==J);",
            "nF=matsize(F)[1];",
            f"degreeOne=(if(nF==0,1,vecprod(vector(nF,k,if(F[k,1][4]==1 && idealnorm(nf,F[k,1])==F[k,1][1] && isprime(F[k,1][1]) && F[k,1][1]<{cutoff},1,0)))==1));",
            "Lrows=if(fb && degreeOne,vector(nF,k,lookup(F[k,1],F[k,2])),[]);",
            "labelsChecked=(fb && degreeOne); labelsComplete=(labelsChecked && if(nF==0,1,vecprod(vector(nF,k,if(Lrows[k][3]>0,1,0)))==1));",
            "cleared=(fb && degreeOne && labelsComplete); attemptedCount=attemptedCount+1; if(labelsChecked,labelsCheckedCount=labelsCheckedCount+1);",
            "if(cleared,clearedCount=clearedCount+1);",
            f'write("{out_rel}/status-{tag}.txt",Str("i={i};j={j};left_square=1;right_square=1;left_norm=1;right_norm=1;reduction_identity=1;cutoff={cutoff};factorback=",fb,";degree_one=",degreeOne,";labels_checked=",labelsChecked,";retained_labels_complete=",labelsComplete,";candidate=",cleared,";J_norm=",idealnorm(nf,J),";F=",F,";Lrows=",Lrows));',
            f"if(cleared,write(\"{out_rel}/candidate-J-{tag}.gp\",Str(\"J=\",J)));",
            f"if(cleared,write(\"{out_rel}/candidate-F-{tag}.gp\",Str(\"F=\",F)));",
            f"if(cleared,write(\"{out_rel}/candidate-alpha-{tag}.gp\",Str(\"alpha=\",alpha)));",
            f"if(cleared,write(\"{out_rel}/candidate-W-{tag}.gp\",Str(\"W=\",W)));",
            f"if(cleared,write(\"{out_rel}/candidate-left-{tag}.gp\",Str(\"I_left=Is[{a}]\")));",
            f"if(cleared,write(\"{out_rel}/candidate-right-{tag}.gp\",Str(\"I_right=Is[{b}]\")));",
            f"if(cleared,write(\"{out_rel}/candidate-Lrows-{tag}.gp\",Str(\"Lrows=\",Lrows)));",
            f"print(\"PAIR_CHECKED i={i} j={j} factorback=\",fb,\" degreeOne=\",degreeOne,\" labelsComplete=\",labelsComplete,\" candidate=\",cleared);",
        ])
    lines.extend([
        'if(attemptedCount!=231,failcheck("incomplete pair traversal"));',
        'if(clearedCount!=0 && clearedCount!=labelsCheckedCount,print("SOME_FACTORBACK_COMPLETE_PAIRS_HAVE_UNLABELLED_SPECIAL_DATUM"));',
        f'write("{out_rel}/summary.txt",Str("RETAINED_CUTOFF_PAIR_COMPLETE attempted=",attemptedCount," cleared=",clearedCount," labelsChecked=",labelsCheckedCount," cutoff={cutoff} FINAL_SUCCESS_MARKER=23"));',
        'print("RETAINED_CUTOFF_PAIR_COMPLETE attempted=",attemptedCount," cleared=",clearedCount," labelsChecked=",labelsCheckedCount," FINAL_SUCCESS_MARKER=23");',
        'quit(23);',
    ])
    script = "\n".join(lines) + "\n"
    GP_SOURCE.write_text(script, encoding="utf-8", newline="\n")
    assert script.count("red=idealred(nf,[W,1]);") == 231
    assert script.count(f"F=idealfactor(nf,J,{cutoff});") == 231
    assert script.count("fb=(idealfactorback(nf,F)==J)") == 231
    assert script.count("lookup(F[k,1],F[k,2])") == 231
    assert script.count("for(") == 1 and script.count("for(ii=1,#LabelTexts,") == 1
    for bad in ("bnfinit", "bnfisprincipal", "idealfromgens", "abort(", "/mnt/d", "D:\\", "D:/"):
        assert bad not in script, bad

    command = ["wsl.exe", "--", "prlimit", "--as=2147483648", "--",
               "/usr/bin/timeout", "--signal=TERM", "--kill-after=10", "240",
               wsl_path(GP), "-f", "-q", wsl_path(GP_SOURCE)]
    (OUT / "command.json").write_text(json.dumps({
        "command": command, "cwd": ".", "addressLimitBytes": 2147483648,
        "timeoutSeconds": 240, "parentTimeoutSeconds": 260,
        "cutoffExclusive": cutoff, "gpScriptSha256": sha256(GP_SOURCE),
        "retainedAuditSha256": sha256(AUDIT), "retainedDatumLabelsSha256": sha256(LABELS),
        "sourceScriptSha256": sha256(SRC), "sourceManifestSha256": sha256(SRC_MANIFEST),
    }, indent=2) + "\n", encoding="utf-8")
    if generate_only:
        print(json.dumps({"status": "PREPARED_NO_GP_EXECUTED", "cutoffExclusive": cutoff,
                          "pairReplays": 231, "gpScriptSha256": sha256(GP_SOURCE)}, indent=2))
        return
    started = time.monotonic()
    with (OUT / "stdout.log").open("x", encoding="utf-8") as stdout, \
            (OUT / "stderr.log").open("x", encoding="utf-8") as stderr:
        try:
            process = subprocess.run(command, cwd=ROOT, stdout=stdout, stderr=stderr,
                                     timeout=260, check=False)
            rc, parent_timeout = process.returncode, False
        except subprocess.TimeoutExpired as exc:
            rc, parent_timeout = "PARENT_TIMEOUT", True
            stderr.write(str(exc))
    elapsed_ms = round((time.monotonic() - started) * 1000)

    statuses = []
    candidates = []
    for ordinal, (i, j) in enumerate(PAIRS):
        path = OUT / f"status-{i}-{j}.txt"
        if not path.is_file():
            break
        status = path.read_text(encoding="utf-8")
        match = re.fullmatch(
            rf"i={i};j={j};left_square=1;right_square=1;left_norm=1;right_norm=1;"
            rf"reduction_identity=1;cutoff={cutoff};factorback=([01]);degree_one=([01]);"
            r"labels_checked=([01]);retained_labels_complete=([01]);candidate=([01]);"
            r"J_norm=([1-9][0-9]*);F=(?:.|\n)+;Lrows=(.*)\n?", status)
        assert match, (ordinal, status[:1000])
        fb, degree, checked, complete, candidate = map(int, match.groups()[:5])
        assert checked == (fb and degree)
        assert complete in (0, checked)
        assert candidate in (0, complete)
        status_hash = sha256(path)
        statuses.append({"ordinal": ordinal, "i": i, "j": j,
                         "factorback": fb, "degreeOne": degree,
                         "labelsChecked": checked, "retainedLabelsComplete": complete,
                         "candidate": candidate, "statusSha256": status_hash})
        if candidate:
            labels_text = match[6].replace("[", "[").strip()
            # Lrows is a flat GP vector of five-integer rows.
            rows = re.findall(r"\[(\d+),(\d+),(\d+),(\d+),(\d+)\]", labels_text)
            assert rows or labels_text == "[]"
            exponent_rows = [tuple(map(int, row)) for row in rows]
            labels_path = materialize_candidate((i, j), None, exponent_rows)
            candidates.append({"i": i, "j": j, "labels": str(labels_path.relative_to(ROOT)).replace("\\", "/")})
    summary_path = OUT / "summary.txt"
    summary = summary_path.read_text(encoding="utf-8").strip() if summary_path.is_file() else ""
    stdout_text = (OUT / "stdout.log").read_text(encoding="utf-8")
    stderr_text = (OUT / "stderr.log").read_text(encoding="utf-8")
    stderr_lines = [line.strip() for line in stderr_text.splitlines() if line.strip()]
    expected_stderr = [
        "***   Warning: new stack size = 268435456 (256.000 Mbytes).",
        "***   Warning: new maximum stack size = 805306368 (768.000 Mbytes).",
    ]
    arithmetic_errors = (any(s in stdout_text for s in ("LOUD_FAILURE", "***", "syntax error"))
                         or stderr_lines != expected_stderr)
    expected = (f"RETAINED_CUTOFF_PAIR_COMPLETE attempted=231 cleared={len(statuses) and sum(s['candidate'] for s in statuses)}"
                f" labelsChecked={sum(s['labelsChecked'] for s in statuses)} cutoff={cutoff} FINAL_SUCCESS_MARKER=23")
    valid = (not parent_timeout and rc == 23 and not arithmetic_errors and
             len(statuses) == 231 and len(candidates) == sum(s["candidate"] for s in statuses) and
             summary == expected)
    outcomes = {
        "status": "VERIFIED_BOUNDED_PAIR_COMPLETION" if valid else "REPLAY_NOT_ACCEPTED",
        "externalDiscoveryNotLean": True,
        "idealfactorLimitInputFormWarning": "The supplied lim=1202630 is not a verified strict-filter guarantee for HNF input: two small HNF controls returned p=3 at lim=3. Read idealfactor-semantics.md. Exact factorback and explicit p<1202630/degree-one/Datum-label guards make this a bounded reduction outcome, not nonmembership.",
        "cutoffExclusive": cutoff,
        "expectedSummary": expected,
        "actualSummary": summary,
        "returnCode": rc,
        "parentTimeout": parent_timeout,
        "elapsedMs": elapsed_ms,
        "stderrLines": stderr_lines,
        "arithmeticErrorsDetected": arithmetic_errors,
        "statusCount": len(statuses),
        "candidateCount": len(candidates),
        "candidates": candidates,
        "negativeMeaning": "Only this exact bounded single reduction did not give a fully retained-labelled representative; no nonmembership or nonprincipality claim.",
        "exit23IsNotCertificate": True,
        "outcomes": statuses,
        "gpScriptSha256": sha256(GP_SOURCE),
    }
    (OUT / "outcomes.json").write_text(json.dumps(outcomes, indent=2) + "\n", encoding="utf-8")
    (OUT / "result.txt").write_text(
        f"GP_RC={rc}\nELAPSED_MS={elapsed_ms}\nPARENT_TIMEOUT={int(parent_timeout)}\n"
        f"STATUS_COUNT={len(statuses)}\nCLEARED={len(candidates)}\n"
        f"VERIFIED_COMPLETION={int(valid)}\nSUMMARY={summary}\n"
        f"CUTOFF_EXCLUSIVE={cutoff}\nGP_SCRIPT_SHA256={sha256(GP_SOURCE)}\n", encoding="utf-8")
    print(json.dumps({key: outcomes[key] for key in (
        "status", "returnCode", "elapsedMs", "statusCount", "candidateCount", "actualSummary")}, indent=2))
    if not valid:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
