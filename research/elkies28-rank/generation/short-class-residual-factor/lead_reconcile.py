#!/usr/bin/env python3
"""Text/integer reconciliation after GP; launches no GP and starts no search."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import sys

assert __debug__
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OUT = HERE / "lead-out"
R0_NORM = 741934510046105573509821347925098690503754815144901758384085026129920000
BOUND_EXCLUSIVE = 1202630
FACTOR_LINE = re.compile(
    r"^FACTOR_INDEX=(\d+);RATIONAL_PRIME=(\d+);INERTIA_DEGREE=(\d+);"
    r"ACTUAL_IDEAL_NORM=(\d+);EXPONENT=(\d+);PRIME_IDEAL=(.*)$")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def unwrap(text: str, symbol: str) -> str:
    body = text.strip()
    prefix = symbol + "=["
    assert body.startswith(prefix) and body.endswith("]"), symbol
    return body[len(prefix):-1]


def split_top_level(text: str, delimiter: str):
    pieces, start, depth = [], 0, 0
    for index, char in enumerate(text):
        if char == "[":
            depth += 1
        elif char == "]":
            depth -= 1
            assert depth >= 0
        elif char == delimiter and depth == 0:
            pieces.append(text[start:index].strip())
            start = index + 1
    assert depth == 0
    pieces.append(text[start:].strip())
    return pieces


def list_items(text: str, symbol: str):
    return split_top_level(unwrap(text, symbol), ";")


def vector_items(row: str):
    assert row.startswith("[") and row.endswith("]")
    return split_top_level(row[1:-1], ",")


def parse_raw_factors(path: Path):
    rows = []
    for index, raw_row in enumerate(list_items(path.read_text(), "F0"), 1):
        fields = split_top_level(raw_row, ",")
        assert len(fields) == 2, (index, len(fields))
        prime_fields = vector_items(fields[0])
        assert len(prime_fields) == 5
        rows.append({
            "index": index,
            "rationalPrime": int(prime_fields[0]),
            "rawPrimeVectorFirstField": int(prime_fields[0]),
            "rawInertiaField": int(prime_fields[3]),
            "exponent": int(fields[1]),
            "primeIdeal": fields[0],
            "rawFactorRow": raw_row,
        })
    return rows


def parse_inspection_rows(path: Path):
    rows = []
    for index, row in enumerate(split_top_level(unwrap(path.read_text(), "factorRows0"), ","), 1):
        fields = vector_items(row)
        assert len(fields) == 5, (index, len(fields))
        rows.append({
            "index": index,
            "rationalPrime": int(fields[0]),
            "inertiaDegree": int(fields[1]),
            "actualIdealNorm": int(fields[2]),
            "exponent": int(fields[3]),
            "primeIdeal": fields[4],
            "serializedFactorRow": row,
        })
    return rows


def compact(text: str):
    return "".join(text.split())


def main():
    # Exactly one raw reconciliation output pair is permitted.
    for name in ("reconciliation.json", "factor-reconciliation.txt"):
        assert not (OUT / name).exists(), name
    result = json.loads((OUT / "attempt.result.json").read_text())
    stdout = (OUT / "attempt.stdout.log").read_text(errors="replace")
    stderr = (OUT / "attempt.stderr.log").read_text(errors="replace")
    clean_execution = (not result["unexpectedGPWarningsOrErrors"] and
                       result["exception"] is None and not result["parentTimedOut"] and
                       result["exitCode"] not in (124, 137, 139, -9, -11, -15))
    previous = json.loads((HERE / "lead-preparation.json").read_text())["previousRejectedArtifactsPinnedReadOnly"]
    previous_unchanged = all(sha256(HERE / name) == digest for name, digest in previous.items())

    raw_path = OUT / "returned-factors.gp"
    inspection_path = OUT / "factor-inspection.gp"
    raw = parse_raw_factors(raw_path) if raw_path.is_file() else []
    inspected = parse_inspection_rows(inspection_path) if inspection_path.is_file() else []
    lines = []
    for line in stdout.splitlines():
        match = FACTOR_LINE.match(line)
        if match:
            lines.append({
                "index": int(match[1]), "rationalPrime": int(match[2]),
                "inertiaDegree": int(match[3]), "actualIdealNorm": int(match[4]),
                "exponent": int(match[5]), "primeIdeal": match[6]})

    comparisons, all_consistent = [], bool(raw) and len(raw) == len(inspected) == len(lines)
    for index in range(max(len(raw), len(inspected), len(lines))):
        consistent = index < len(raw) and index < len(inspected) and index < len(lines)
        row = {"index": index + 1, "consistent": consistent}
        if consistent:
            r, s, line = raw[index], inspected[index], lines[index]
            p, f, norm, exponent = s["rationalPrime"], s["inertiaDegree"], s["actualIdealNorm"], s["exponent"]
            checks = {
                "consecutiveIndex": r["index"] == s["index"] == line["index"] == index + 1,
                "rawPrimeMatches": r["rationalPrime"] == r["rawPrimeVectorFirstField"] == p == line["rationalPrime"],
                "rawInertiaMatches": r["rawInertiaField"] == f == line["inertiaDegree"],
                "rawExponentPositiveAndMatches": r["exponent"] > 0 and r["exponent"] == exponent == line["exponent"],
                "inspectedIdealNormMatchesLog": norm == line["actualIdealNorm"],
                "actualNormEqualsPrimePower": norm == p ** f,
                "primeIdealSerializationMatchesRaw": compact(s["primeIdeal"]) == compact(r["primeIdeal"]),
                "primeIdealLogMatchesRaw": compact(line["primeIdeal"]) == compact(r["primeIdeal"]),
            }
            consistent = all(checks.values())
            all_consistent = all_consistent and consistent
            row.update({
                "rationalPrime": p, "inertiaDegree": f, "actualIdealNorm": norm,
                "exponent": exponent, "degreeOneAndBelow1202630": f == 1 and norm == p and p < BOUND_EXCLUSIVE,
                "checks": checks, "rawPrimeVector": r["primeIdeal"], "serializedFactorRow": s["serializedFactorRow"]})
        comparisons.append(row)

    fb = result["markers"]["factorbackR0"] and "FACTORBACK_EQUALS_LITERAL_R0=1" in stdout
    structure_ok = result["markers"]["factorStructureOK"] and "FACTOR_STRUCTURE_OK=1" in stdout
    norm_product = None
    if all_consistent:
        norm_product = 1
        for row in inspected:
            norm_product *= row["actualIdealNorm"] ** row["exponent"]
        if fb and norm_product != R0_NORM:
            all_consistent = False
    small = all(row["degreeOneAndBelow1202630"] for row in comparisons) if comparisons and all_consistent else False
    small_marker = ("ALL_DEGREE_ONE_NORM_P_AT_MOST_1202629=" + ("1" if small else "0")) in stdout
    label_lines = [line for line in stdout.splitlines() if line.startswith("RETAINED_LABEL_INDEX=")]
    label_scan_complete = len(label_lines) == len(raw) and (OUT / "retained-label-inspection.gp").is_file()
    labels_complete_marker = result["markers"]["retainedLabelsComplete"] and "ALL_ACTUAL_RETAINED_LABEL_HNF_IDENTITIES_FOUND=1" in stdout
    candidate_files = sorted(path.name for path in OUT.glob("candidate-*.gp"))

    if not clean_execution:
        status = result["status"] if result["status"].startswith("REJECTED") else result["status"]
        accepted_arithmetic = False
    elif not all_consistent or not small_marker:
        status = "REJECTED_RECONCILIATION_MISMATCH"
        accepted_arithmetic = False
    elif result["exitCode"] == 24 and result["markers"]["incompleteFactorback"] and not fb:
        status = "INCOMPLETE_FACTORBACK_NO_CLASS_CONCLUSION"
        accepted_arithmetic = True
    elif fb and structure_ok and result["exitCode"] == 25 and not small and result["markers"]["higherDegreeOrBigPrime"] and not candidate_files:
        status = "COMPLETE_FACTORIZATION_NOT_ALL_RETAINED_DEGREE_ONE_SMALL_NO_CANDIDATE"
        accepted_arithmetic = True
    elif fb and structure_ok and result["exitCode"] == 25 and small and label_scan_complete and not labels_complete_marker and result["markers"]["unknownRetainedLabel"] and not candidate_files:
        status = "COMPLETE_FACTORIZATION_UNKNOWN_RETAINED_LABEL_NO_CANDIDATE"
        accepted_arithmetic = True
    elif (fb and structure_ok and small and label_scan_complete and labels_complete_marker and
          result["exitCode"] == 23 and result["completeCandidateGuards"] and len(candidate_files) == 6):
        status = "CANDIDATE_EXTERNAL_EXACT_PENDING_INDEPENDENT_LEAD_REPLAY"
        accepted_arithmetic = True
    else:
        status = "REJECTED_RECONCILIATION_GUARDS_DONT_MATCH_OUTCOME"
        accepted_arithmetic = False

    accepted_factorback = bool(accepted_arithmetic and clean_execution and fb and all_consistent)
    accepted_complete = bool(accepted_factorback and structure_ok and result["exitCode"] != 24)
    accepted_inspection = bool(accepted_arithmetic and all_consistent and structure_ok)
    candidate = status == "CANDIDATE_EXTERNAL_EXACT_PENDING_INDEPENDENT_LEAD_REPLAY"
    report = {
        "status": status,
        "runnerStatus": result["status"],
        "gpReturnCode": result["exitCode"],
        "cleanExecutionNoUnexpectedWarningsOrErrors": clean_execution,
        "rawFactorCountDynamicallyObserved": len(raw),
        "perFactorInspectionCount": len(inspected),
        "perFactorLogCount": len(lines),
        "rawAndSerializedAndLoggedPerFactorReconciliation": all_consistent,
        "perFactorComparisons": comparisons,
        "productOfActualIdealNormsToExponents": str(norm_product) if norm_product is not None else None,
        "literalR0Norm": str(R0_NORM),
        "normProductEqualsLiteralR0Norm": norm_product == R0_NORM if norm_product is not None else False,
        "acceptedFactorback": accepted_factorback,
        "acceptedCompleteFactorization": accepted_complete,
        "acceptedActualIdealNormInspection": accepted_inspection,
        "allFactorsDegreeOneNormPrimeAndPBelow1202630": small,
        "acceptedRetainedLabelScanComplete": bool(accepted_arithmetic and label_scan_complete),
        "allActualRetainedLabelIdentitiesComplete": bool(candidate),
        "candidate": candidate,
        "candidateFiles": candidate_files,
        "retainedLabelLookupAttempted": bool(label_lines),
        "previousRejectedArtifactsUnchanged": previous_unchanged,
        "additionalGPProcessesForReconciliation": 0,
        "classMembershipConclusion": False,
        "nonmembershipConclusion": False,
        "nonprincipalityConclusion": False,
        "mathematicalLevel": (
            "external exact arithmetic candidate only; independent lead replay and semantic audit required"
            if candidate else
            "clean direct literal-R0 factorization with reconciled factor inspections; noncandidate only, with no class-membership conclusion"
            if accepted_arithmetic else "no accepted arithmetic result from this execution"),
        "stdoutSha256": sha256(OUT / "attempt.stdout.log"),
        "stderrSha256": sha256(OUT / "attempt.stderr.log"),
        "returnedFactorsSha256": sha256(raw_path) if raw_path.exists() else None,
        "factorInspectionSha256": sha256(inspection_path) if inspection_path.exists() else None,
        "prohibitedConclusions": result["prohibitedConclusions"],
    }
    table = [
        "status=" + status,
        "gpReturnCode=" + str(result["exitCode"]),
        "rawFactorCountDynamicallyObserved=" + str(len(raw)),
        "rawAndSerializedAndLoggedPerFactorReconciliation=" + str(all_consistent),
        "factorbackAccepted=" + str(accepted_factorback),
        "completeFactorizationAccepted=" + str(accepted_complete),
        "allFactorsDegreeOneNormPrimeAndPBelow1202630=" + str(small),
        "candidate=" + str(candidate),
        "mathematicalLevel=" + report["mathematicalLevel"],
        "", "index | raw p | raw f | exponent | actual ideal norm | norm=p^f | p<1202630 degree-one",
    ]
    for row in comparisons:
        if "rationalPrime" not in row:
            table.append(f'{row["index"]} | INCOMPLETE | | | | |')
            continue
        table.append(
            f'{row["index"]} | {row["rationalPrime"]} | {row["inertiaDegree"]} | {row["exponent"]} | '
            f'{row["actualIdealNorm"]} | {row["checks"]["actualNormEqualsPrimePower"]} | {row["degreeOneAndBelow1202630"]}')
        table.append("  raw prime vector: " + row["rawPrimeVector"])
        table.append("  serialized inspection row: " + row["serializedFactorRow"])
    table.extend(["", "stdout sha256=" + report["stdoutSha256"], "stderr sha256=" + report["stderrSha256"],
                  "No class-membership, nonmembership, nonprincipality, surjectivity, delta, rank, or pmax theorem conclusion."])
    (OUT / "factor-reconciliation.txt").write_text("\n".join(table) + "\n")
    (OUT / "reconciliation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key != "perFactorComparisons"}, indent=2))


if __name__ == "__main__":
    main()
