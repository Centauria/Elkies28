#!/usr/bin/env python3
"""Independent exact checks of pilot.json; no new factor discovery is done.

This validates files and integer literals, not a Lean whole-row theorem.  It
intentionally recomputes the cubic norm and every selected datum congruence
without calling functions from the discovery generator.
"""
import json
import math
from pathlib import Path
import re

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
PILOT = json.loads((HERE.parent / "pilot.json").read_text(encoding="utf-8"))
COUNT = json.loads((HERE.parent / "metadata" / "count.json").read_text(encoding="utf-8"))
SMALL_NINE = {2, 3, 5, 7, 11, 13, 17, 19, 48463}
verified = []
datum_names = set()


def tiny_trial_prime(p):
    assert p >= 2
    if p % 2 == 0:
        return p == 2
    q = 3
    while q * q <= p:
        if p % q == 0:
            return False
        q += 2
    return True


def raw_leaf(raw, expected_text):
    leaf = raw // 200
    path = ROOT / f"proof/raw/K28C{leaf:03d}.lean"
    body = path.read_text(encoding="utf-8").split(
        "def rawData : List Column := [", 1)[1].split("]\n\ntheorem rawData_length", 1)[0]
    entries = [line.strip().rstrip(",") for line in body.splitlines() if line.strip()]
    assert 0 <= raw % 200 < len(entries) <= 200
    assert entries[raw % 200] == expected_text


for key in ("row0PositiveControl", "secondNonScalarCandidate"):
    row = PILOT[key]
    assert row["discoveryStatus"] == "external exact data only; not a Lean row theorem"
    assert not row["obstacles"] and not row["unaccountedNonzeroDecodedEntries"]
    assert row["candidateAcceptedForSmallPilot"] and row["factorizationComplete"]
    a, b = row["a"], row["b"]
    c = row["normConstants"]
    c1, k, cub_a, cub_c = c["c1"], c["k"], c["cubA"], c["cubC"]
    s = a * c1 - b * k
    norm = s**3 + cub_a * s * b**2 + cub_c * b**3
    assert s == row["scaledNumeratorS"]
    assert norm == row["algebraicNorm"] != 0
    assert abs(norm) == row["absoluteNorm"] == row["factorProduct"]
    assert row["normSign"] == (-1 if norm < 0 else 1)
    assert math.prod(x["primeDivisorExactPower"] for x in row["absoluteNormFactorization"]) == abs(norm)
    assert row["remainingCofactor"] == 1
    factors = {x["rationalPrime"]: x["multiplicity"] for x in row["absoluteNormFactorization"]}
    assert all(tiny_trial_prime(p) for p in factors)
    assert all(x["class"] in {"c1", "small_other", "selected"}
               for x in row["absoluteNormFactorization"])
    assert all(factors.get(p, 0) >= e for p, e in
               {2: 10, 5: 3, 7: 2, 11: 1, 13: 2, 17: 2, 19: 1}.items())
    assert all(x["class"] == "small_other" for x in row["absoluteNormFactorization"]
               if x["rationalPrime"] in {3, 48463})

    entries = row["rawCSR"]["entries"]
    assert len(entries) == row["rawCSR"]["entryCount"]
    selected = [x for x in entries if x["supportClass"] == "selected"]
    assert selected == row["selectedDatumCoordinates"]
    selected_primes = [x["rationalPrime"] for x in selected]
    assert len(selected_primes) == len(set(selected_primes))
    assert row["locallySupportedInjectivityEvidence"]["pairwiseDistinctRationalPrimes"]
    assert row["deletedRawCoordinates"] == [x for x in entries if x["retainedCoordinate"] is None]

    for x in entries:
        raw, p, coeff = x["rawCoordinate"], x["rationalPrime"], x["signedCoefficient"]
        assert 0 <= raw < 92945 and coeff != 0
        assert x["signedField"] == (2 * abs(coeff) + (1 if coeff < 0 else 0))
        assert factors.get(p, 0) == x["normMultiplicity"]
        raw_leaf(raw, x.get("datum", x)["rawDataEntryText"])
        if x["supportClass"] == "small_rational":
            assert p in SMALL_NINE
            assert x["rawColumn"] == raw and x["rationalPrime"] == p
            source = (ROOT / x["rawColumnDefinition"]).read_text(encoding="utf-8")
            assert re.search(rf"noncomputable def column{raw:03d} : Column :=\s*"
                             rf"{x['columnConstructor']}\s+{raw}\s+{p}\b", source)
            assert x["smallRationalEvidence"]["rawDataColumnRationalPrime"] == p
            continue
        assert x["supportClass"] == "selected" and x["retainedCoordinate"] is not None
        d = x["datum"]
        r, t = d["rawRoot"], d["translatedRoot"]
        assert d["rawCoordinate"] == d["rawColumn"] == raw
        assert d["rationalPrime"] == p and d["rawLeafListPosition"] == raw % 200
        path = ROOT / d["datumDefinition"]
        text = path.read_text(encoding="utf-8")
        number = d["datumName"].rsplit("datum", 1)[1]
        match = re.search(rf"def datum{number} : Datum :=\s*"
                          rf"⟨{raw}, {p}, {r}, {t}, prime_{p}, exponent_{p},", text)
        assert match
        datum_names.add((path.relative_to(ROOT).as_posix(), d["datumName"]))
        check = x["selectedDatumChecks"]
        assert check["notPDividesB"] and b % p != 0 and check["bModP"] == b % p
        assert check["rootCongruenceRemainder"] == 0
        assert a + b*r == p * check["rootCongruenceQuotient"]
        assert abs(norm) == p * check["absoluteNormDivisibilityQuotient"]
        assert check["pDividesAlgebraicNormNatAbs"]
        assert norm % p**(factors[p] + 1) != 0
        assert check["pToMultiplicityPlusOneDoesNotDivideAlgebraicNormNatAbs"]
        assert check["c1ResidueNonzero"] and c1 % p != 0
        assert (-c1*r-k-t) % p == check["modelChangeRemainder"] == 0
        assert (t**3+cub_a*t+cub_c) % p == check["translatedMonicRootRemainder"] == 0
        assert check["externalTrialDivisionPrime"] and tiny_trial_prime(p)
        assert coeff == factors[p] == x["expectedRawPrincipalExponentFromNormAtom"]
        assert x["decodedCoefficientMatchesNormAtom"]
    verified.append({"record": key, "sourceRowTested": row["sourceRowTested"],
                     "rawEntries": len(entries), "selected": len(selected),
                     "deleted": len(row["deletedRawCoordinates"]),
                     "remainingCofactor": row["remainingCofactor"]})

control, second = PILOT["row0PositiveControl"], PILOT["secondNonScalarCandidate"]
assert (control["a"], control["b"]) == (-14793034398038, 3)
assert (second["a"], second["b"], second["sourceRowTested"]) == (-14792492632496, 5, 1)
assert any(x["rawCoordinate"] == 46754 and x["retainedCoordinate"] == 46750
           for x in control["rawCSR"]["entries"])
assert any(x["rawCoordinate"] == 51875 and x["retainedCoordinate"] == 51866
           for x in second["rawCSR"]["entries"])
assert not second["deletedRawCoordinates"] and not second["obstacles"]
assert not any(x["class"] == "unclassified" for x in second["absoluteNormFactorization"])
assert COUNT["secondSourceRowI"] == 1 and COUNT["secondCandidateK"] == [57766]
assert len(second["absoluteNormFactorization"]) == 21
assert len(second["selectedDatumCoordinates"]) == 13
assert 2 <= PILOT["scope"]["scanLimit"] <= 10
assert PILOT["scope"]["leanCertifiedWholeRow"] is False
assert len(PILOT["remainingLeanSemanticProofObligations"]) == 9
summary = {"exactFileChecks": "pass", "records": verified,
           "uniqueDatumFilesRead": len({x[0] for x in datum_names}),
           "uniqueDatumsRead": len(datum_names),
           "row0ControlKeepCounterexample": [46754, 46750],
           "secondRowKeepCounterexample": [51875, 51866],
           "semanticStatus": "discovery plus separately compiled arithmetic literals, not a Lean whole-row theorem"}
print(json.dumps(summary, indent=2))
