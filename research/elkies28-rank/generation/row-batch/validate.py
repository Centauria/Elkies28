#!/usr/bin/env python3
"""Independent exact replay of discovery.json, without importing its generator.

Reads actual FullData CSR/inverse/keep slots, RelationInput, raw leaves and
Datum literals.  Recomputes the complete norm division by actual support
primes, every selected congruence/valuation, SmallNine facts, and all certified
pivot/residual occurrences.  Only requested slots and table matches are kept.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
from pathlib import Path
import re
import time

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
PROOF = ROOT / "proof"
DATA = ROOT / "research" / "elkies28-rank" / "data"
DOC = json.loads((HERE.parent / "discovery.json").read_text(encoding="utf-8"))
BASE, EXP, RAW, RETAINED, ROWS = 131072, 32, 92945, 92638, 149155
C1, K = 64023127168000, 3436517841995946837496929249
CUB_A = -35676022072134269484503481261046298223875964999429256003
CUB_C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
C1_FACTORS = {2: 10, 5: 3, 7: 2, 11: 1, 13: 2, 17: 2, 19: 1}
SMALL_NINE = {2, 3, 5, 7, 11, 13, 17, 19, 48463}


def packed(path: Path, page: str, count: int, per_page: int, width: int,
           wanted: set[int], match_values: set[int] | None = None):
    """Return requested slots, or only positions whose value is in match_values."""
    body = path.read_text(encoding="utf-8").split(
        f"private def {page} (p : Nat) : Nat :=\n", 1)[1].split("\n\n", 1)[0]
    lines = iter(body.splitlines())
    out = {} if match_values is None else {v: [] for v in match_values}

    def visit(lo: int, hi: int) -> None:
        line = next(lines).strip()
        branch = re.fullmatch(r"if p < ([0-9]+) then", line)
        if branch:
            mid = int(branch[1])
            assert lo < mid < hi
            visit(lo, mid)
            assert next(lines).strip() == "else"
            visit(mid, hi)
            return
        assert hi == lo + 1 and re.fullmatch(r"0x[0-9a-fA-F]+", line)
        word = int(line, 16)
        assert word >> (per_page * width) == 0
        for index in range(lo * per_page, min((lo + 1) * per_page, count)):
            digit = word & ((1 << width) - 1)
            word >>= width
            if match_values is None:
                if index in wanted:
                    out[index] = digit
            elif digit in match_values:
                out[digit].append(index)

    visit(0, (count + per_page - 1) // per_page)
    assert next(lines, None) is None
    if match_values is None:
        assert len(out) == len(wanted)
    return out


def decode_row(code: int):
    count, tail = code % BASE, code // BASE
    result, previous = [], -1
    for _ in range(count):
        tail, word = divmod(tail, BASE * EXP)
        field, col = divmod(word, BASE)
        assert previous < col < RAW and 2 <= field < EXP
        coefficient = (-1 if field & 1 else 1) * (field // 2)
        assert coefficient != 0
        result.append((col, field, coefficient))
        previous = col
    assert tail == 0
    return result


def rational_column(raw: int):
    with (DATA / "Columns.txt").open(encoding="utf-8") as handle:
        for expected, line in enumerate(handle):
            if expected > raw:
                break
            if expected == raw:
                r, p, label = line.split()
                assert int(r) == raw
                return int(p), label
    raise AssertionError(raw)


def raw_leaf(raw: int, expected: str):
    path = PROOF / "raw" / f"K28C{raw // 200:03d}.lean"
    text = path.read_text(encoding="utf-8")
    body = text.split("def rawData : List Column := [", 1)[1].split(
        "]\n\ntheorem rawData_length", 1)[0]
    entries = [x.strip().rstrip(",") for x in body.splitlines() if x.strip()]
    assert 0 <= raw % 200 < len(entries) <= 200
    assert entries[raw % 200] == expected


def check_datum(x):
    d = x["datum"]
    raw, p = x["rawCoordinate"], x["rationalPrime"]
    raw_leaf(raw, d["rawDataEntryText"])
    match = re.fullmatch(
        r"Elkies28.K28Column.ofDatum Elkies28.(K28[A-Z]\d{3}).datum(\d{3})",
        d["rawDataEntryText"])
    assert match
    module, number = match.groups()
    path = PROOF / "roots" / f"{module}.lean"
    text = path.read_text(encoding="utf-8")
    found = re.search(
        rf"def datum{number} : Datum :=\s*"
        rf"⟨(?P<raw>\d+), (?P<p>\d+), (?P<r>\d+), (?P<t>-?\d+), "
        rf"prime_(?P<pp>\d+), exponent_(?P<pe>\d+),", text)
    assert found
    got = {key: int(found.group(key)) for key in ("raw", "p", "r", "t", "pp", "pe")}
    assert got["raw"] == raw and got["p"] == got["pp"] == got["pe"] == p
    assert d["rawCoordinate"] == d["rawColumn"] == raw
    assert d["rawLeafListPosition"] == raw % 200
    assert d["rationalPrime"] == p and d["rawRoot"] == got["r"]
    assert d["translatedRoot"] == got["t"]
    assert d["datumName"] == f"Elkies28.{module}.datum{number}"
    assert d["datumDefinition"] == path.relative_to(ROOT).as_posix()
    return got["r"], got["t"]


def check_small(x):
    raw, p = x["rawCoordinate"], x["rationalPrime"]
    assert x["supportClass"] == "small_rational" and p in SMALL_NINE
    assert x["smallRationalEvidence"]["smallNineMember"]
    assert x["smallRationalEvidence"]["rawDataColumnRationalPrime"] == p
    if "datum" in x:
        check_datum(x)
        return
    raw_leaf(raw, x["rawDataEntryText"])
    assert x["rawDataEntryText"] == f"Elkies28.K28Special.column{raw:03d}"
    source = (ROOT / x["rawColumnDefinition"]).read_text(encoding="utf-8")
    assert re.search(rf"noncomputable def column{raw:03d} : Column :=\s*"
                     rf"{x['columnConstructor']}\s+{raw}\s+{p}\b", source)
    assert x["rawColumn"] == raw


def tiny_prime(p: int):
    assert p >= 2
    if p % 2 == 0:
        return p == 2
    q = 3
    while q * q <= p:
        if p % q == 0:
            return False
        q += 2
    return True


def main():
    assert DOC["schema"] == "elkies28.localized-row-batch.exact-discovery.v1"
    scope = DOC["scope"]
    assert scope["sourceRangeAllowed"] == [2, 9]
    assert scope["candidateCodesMaterialized"] <= 8
    assert scope["candidateRowsAttempted"] == [x["sourceRowTested"] for x in DOC["attempts"]]
    assert scope["candidateRowsNotAttemptedAfterStop"] == DOC["unattemptedAfterStop"]
    accepted = DOC["acceptedCandidate"]
    if accepted is not None:
        assert accepted == DOC["attempts"][-1]
        assert accepted["candidateAcceptedForSmallPilot"]
        assert DOC["unattemptedAfterStop"]
    source_rows = {x["sourceRowTested"] for x in DOC["attempts"]}
    row_codes = packed(PROOF / "FullData" / "Payload.lean", "rowCodePage",
                       ROWS, 16, 586, source_rows)
    all_raw = {x["rawCoordinate"] for row in DOC["attempts"]
               for x in row["rawCSR"]["entries"]}
    inverses = packed(PROOF / "FullData" / "Projection.lean", "invCodePage",
                      RAW, 64, 17, all_raw)
    retained_slots = {x["retainedCoordinate"] for row in DOC["attempts"]
                      for x in row["rawCSR"]["entries"]
                      if x["retainedCoordinate"] is not None}
    keeps = packed(PROOF / "FullData" / "Projection.lean", "keepCodePage",
                   RETAINED, 64, 17, retained_slots)
    requested = set(scope["candidateRowsRequested"])
    pivot = packed(PROOF / "KrylovData" / "Tables" / "PivotRow.lean",
                   "pivotRowPage", 83418, 64, 18, set(), requested)
    residual = packed(PROOF / "KrylovData" / "Tables" / "ResidualRow.lean",
                      "residualRowPage", 9200, 64, 18, set(), requested)
    # RelationInput is read only through the greatest attempted source row.
    producers = {}
    with (DATA / "RelationInput.txt").open(encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, 1):
            if line_number - 1 in source_rows:
                producers[line_number - 1] = ast.literal_eval(line)
            if line_number > max(source_rows):
                break
    summaries = []
    for row in DOC["attempts"]:
        i, a, b = row["sourceRowTested"], row["a"], row["b"]
        assert [a, b] == producers[i][:2] == row["producerMetadata"][:2]
        assert row["relationInputLine"] == i + 1
        expected_occurrences = ([{"family": "pivot", "candidateK": k, "sourceRow": i}
                                 for k in pivot[i]] +
                                [{"family": "residual", "candidateK": 83418 + j,
                                  "residualIndex": j, "sourceRow": i}
                                 for j in residual[i]])
        assert row["naturalCertifiedFamilyOccurrences"] == expected_occurrences
        assert all(x["candidateK"] != i for x in expected_occurrences)
        entries = row["rawCSR"]["entries"]
        actual = decode_row(row_codes[i])
        assert [(x["rawCoordinate"], x["signedField"], x["signedCoefficient"])
                for x in entries] == actual
        assert len(entries) == row["rawCSR"]["entryCount"]
        for x in entries:
            raw = x["rawCoordinate"]
            p, label = rational_column(raw)
            assert p == x["rationalPrime"] and label == x["rawColumnLabel"]
            retained = x["retainedCoordinate"]
            if retained is None:
                assert inverses[raw] == RETAINED
            else:
                assert inverses[raw] == retained and keeps[retained] == raw
        assert row["deletedRawCoordinates"] == [
            x for x in entries if x["retainedCoordinate"] is None]
        s = a * C1 - b * K
        norm = s**3 + CUB_A * s * b**2 + CUB_C * b**3
        assert s == row["scaledNumeratorS"] and norm == row["algebraicNorm"] != 0
        assert abs(norm) == row["absoluteNorm"] == row["factorProduct"]
        remaining = abs(norm)
        multiplicities = {}
        for p in sorted({x["rationalPrime"] for x in entries}):
            e = 0
            while remaining % p == 0:
                remaining //= p
                e += 1
            if e:
                multiplicities[p] = e
        recorded_factors = {x["rationalPrime"]: x["multiplicity"]
                            for x in row["absoluteNormFactorization"]}
        assert recorded_factors == multiplicities
        assert remaining == row["remainingCofactor"]
        assert math.prod(p**e for p, e in multiplicities.items()) == row["factorProduct"]
        assert all(tiny_prime(p) for p in multiplicities)
        selected = [x for x in entries if x["supportClass"] == "selected"]
        assert selected == row["selectedDatumCoordinates"]
        assert len({x["rationalPrime"] for x in selected}) == len(selected)
        for x in entries:
            p = x["rationalPrime"]
            assert x["normMultiplicity"] == multiplicities.get(p, 0)
            if x["supportClass"] == "small_rational":
                check_small(x)
                continue
            assert x["supportClass"] == "selected" and x["retainedCoordinate"] is not None
            r, t = check_datum(x)
            c = x["selectedDatumChecks"]
            assert c["rootCongruenceRemainder"] == 0
            assert a + b*r == p*c["rootCongruenceQuotient"]
            assert c["notPDividesB"] and b % p == c["bModP"] != 0
            assert c["pDividesAlgebraicNormNatAbs"] and abs(norm) % p == 0
            assert abs(norm) == p*c["absoluteNormDivisibilityQuotient"]
            assert norm % p**(multiplicities[p] + 1) != 0
            assert c["pToMultiplicityPlusOneDoesNotDivideAlgebraicNormNatAbs"]
            assert c["c1ResidueNonzero"] and C1 % p != 0
            assert (-C1*r-K-t) % p == c["modelChangeRemainder"] == 0
            assert (t**3+CUB_A*t+CUB_C) % p == c["translatedMonicRootRemainder"] == 0
            assert tiny_prime(p) and c["externalTrialDivisionPrime"]
            assert x["signedCoefficient"] == multiplicities[p]
            assert x["decodedCoefficientMatchesNormAtom"]
        for factor in row["absoluteNormFactorization"]:
            p, e = factor["rationalPrime"], factor["multiplicity"]
            assert factor["primeDivisorExactPower"] == p**e
            if p in C1_FACTORS:
                assert factor["class"] == "c1"
                assert factor["c1Multiplicity"] == C1_FACTORS[p]
            elif p in {3, 48463}:
                assert factor["class"] == "small_other"
            else:
                assert factor["class"] == "selected"
                actual_raw = [x["rawCoordinate"] for x in selected if x["rationalPrime"] == p]
                assert factor["selectedRawCoordinates"] == actual_raw
        if row["candidateAcceptedForSmallPilot"]:
            assert not row["obstacles"] and not row["unaccountedNonzeroDecodedEntries"]
            assert remaining == 1 and row["factorizationComplete"]
            assert all(p in SMALL_NINE or p in {x["rationalPrime"] for x in selected}
                       for p in multiplicities)
        else:
            assert row["obstacles"] or remaining != 1
        summaries.append({"sourceRow": i, "rawEntries": len(entries),
                          "selected": len(selected),
                          "small": len(entries)-len(selected),
                          "deleted": len(row["deletedRawCoordinates"]),
                          "remainingCofactor": remaining,
                          "accepted": row["candidateAcceptedForSmallPilot"],
                          "occurrences": expected_occurrences})
    for path_string, digest in DOC["inputSha256"].items():
        assert hashlib.sha256((ROOT / path_string).read_bytes()).hexdigest() == digest
    out = {"status": "pass", "schema": DOC["schema"],
           "attemptedSourceRows": sorted(source_rows),
           "unattemptedAfterStop": DOC["unattemptedAfterStop"],
           "records": summaries,
           "literalFullDataDecodeKeepInvAndDatumChecks": True,
           "completeSupportPrimeDivisionAndResidualCheck": True,
           "independentInputSha256Replay": True,
           "semanticStatus": "external exact replay, not itself a Lean theorem"}
    (HERE.parent / "validation.json").write_text(
        json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
