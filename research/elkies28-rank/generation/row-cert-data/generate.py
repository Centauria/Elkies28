#!/usr/bin/env python3
"""Small exact discovery pilot for raw K28 non-scalar row certificates.

This script performs external integer/data discovery only.  It is not a Lean
proof, a producer/row semantic identification, or a class-group computation.
It reads literal Lean CSR/keep/raw-leaf/Datum sources and RelationInput.txt.
No Pollard rho, general large-integer factorization, BDF, short-ideal, or
class-group calculation is used.

Run from the repository root with the bundled Python, for example:
  python -B research/elkies28-rank/generation/row-cert-data/generate.py \
    --max-candidates 10

The scan uses row 0 as a positive control, prefers source candidates occurring
in KrylovData's pivot/residual tables, and stops after the second success.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
from pathlib import Path
import re
import sys
from typing import Iterable

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
PROOF = ROOT / "proof"
DATA = ROOT / "research" / "elkies28-rank" / "data"
FULL = PROOF / "FullData"
ROWS, RAW, RETAINED = 149155, 92945, 92638
BASE, EXP = 131072, 32
LEAF_SIZE = 200
PIVOT_COUNT, RESIDUAL_COUNT = 83418, 9200
SMALL_NINE = {2, 3, 5, 7, 11, 13, 17, 19, 48463}

# Literal values read from proof/K28Cubic.lean.  No name-based semantic
# substitution: the norm formula below is linearNorm from K28LinearFactorNorm.
C1 = 64023127168000
K = 3436517841995946837496929249
CUB_A = -35676022072134269484503481261046298223875964999429256003
CUB_C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
C1_FACTORS = {2: 10, 5: 3, 7: 2, 11: 1, 13: 2, 17: 2, 19: 1}
assert math.prod(p**e for p, e in C1_FACTORS.items()) == C1

USED_SOURCES: set[Path] = set()


def source_text(path: Path) -> str:
    USED_SOURCES.add(path)
    return path.read_text(encoding="utf-8")


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def packed_slots(path: Path, page: str, count: int, per_page: int,
                 width: int, wanted: Iterable[int] | None = None):
    """Decode the same little-endian slots as probe_relations.table.

    If wanted is supplied, only those slots are materialized, although the
    complete binary-page syntax is traversed.  This avoids expanding 149155
    large CSR integers for a two-row pilot.
    """
    body = source_text(path).split(
        f"private def {page} (p : Nat) : Nat :=\n", 1)[1].split("\n\n", 1)[0]
    lines = iter(body.splitlines())
    targets = None if wanted is None else set(wanted)
    if targets is not None:
        assert all(0 <= i < count for i in targets)
    out = [] if targets is None else {}

    def go(lo: int, hi: int) -> None:
        line = next(lines).strip()
        match = re.fullmatch(r"if p < ([0-9]+) then", line)
        if match:
            mid = int(match[1])
            assert lo < mid < hi
            go(lo, mid)
            assert next(lines).strip() == "else"
            go(mid, hi)
        else:
            assert hi == lo + 1 and re.fullmatch(r"0x[0-9a-fA-F]+", line)
            page_indices = range(lo * per_page, min((lo + 1) * per_page, count))
            if targets is None or any(i in targets for i in page_indices):
                value = int(line, 16)
                assert value >> (width * per_page) == 0
                for i in page_indices:
                    digit = value & ((1 << width) - 1)
                    value >>= width
                    if targets is None:
                        out.append(digit)
                    elif i in targets:
                        out[i] = digit

    go(0, (count + per_page - 1) // per_page)
    assert next(lines, None) is None
    if targets is None:
        assert len(out) == count
    else:
        assert set(out) == targets
    return out


def decode_raw_row(code: int, source_row: int):
    count, tail = code % BASE, code // BASE
    entries = []
    previous = -1
    for _ in range(count):
        tail, word = divmod(tail, BASE * EXP)
        field, column = divmod(word, BASE)
        assert previous < column < RAW and 2 <= field < EXP, (source_row, previous, column, field, count)
        coefficient = (-1 if field & 1 else 1) * (field // 2)
        assert coefficient != 0
        entries.append({"rawCoordinate": column, "signedField": field,
                        "signedCoefficient": coefficient})
        previous = column
    assert tail == 0, f"nonzero packed tail in FullData row {source_row}"
    return entries


def relation_inputs(limit: int):
    result = []
    # Do not load all 149155 producer records for this small scan.
    with (DATA / "RelationInput.txt").open(encoding="utf-8") as handle:
        USED_SOURCES.add(DATA / "RelationInput.txt")
        for line_number, line in enumerate(handle, 1):
            if line_number > limit:
                break
            value = ast.literal_eval(line)
            assert isinstance(value, list) and len(value) == 4
            assert all(isinstance(x, int) for x in value)
            result.append({"relationInputLine": line_number,
                           "producerMetadata": value})
    assert len(result) == limit
    return result


def column_data():
    columns = []
    for expected_raw, line in enumerate(source_text(DATA / "Columns.txt").splitlines()):
        raw_text, prime_text, label = line.split()
        assert int(raw_text) == expected_raw
        columns.append({"rationalPrime": int(prime_text), "label": label})
    assert len(columns) == RAW
    return columns


DATUM_RE_TEMPLATE = (
    r"def datum{number} : Datum :=\s*"
    r"⟨(?P<raw>\d+), (?P<p>\d+), (?P<r>\d+), (?P<t>-?\d+), "
    r"prime_(?P<pp>\d+), exponent_(?P<pe>\d+),"
)


_DATUM_CACHE: dict[int, dict] = {}
_SPECIAL_CACHE: dict[int, dict] = {}


def raw_leaf_entry(raw: int):
    leaf, position = divmod(raw, LEAF_SIZE)
    path = PROOF / "raw" / f"K28C{leaf:03d}.lean"
    text = source_text(path)
    body = text.split("def rawData : List Column := [", 1)[1].split(
        "]\n\ntheorem rawData_length", 1)[0]
    entries = [line.strip().rstrip(",") for line in body.splitlines() if line.strip()]
    expected_length = min(LEAF_SIZE, RAW - leaf * LEAF_SIZE)
    start = leaf * LEAF_SIZE
    assert len(entries) == expected_length and 0 <= position < expected_length
    assert (f"rawData.map Column.rawColumn = List.range' {start} {expected_length}"
            in text)
    return relative(path), entries[position]


def verify_norm_definition() -> None:
    """Check the hand-transcribed inputs against the actual Lean definitions."""
    cubic = source_text(PROOF / "K28Cubic.lean")
    for name, value in (("c1", C1), ("k", K), ("cubA", CUB_A), ("cubC", CUB_C)):
        assert re.search(rf"def {name} : ℤ := {value}\n", cubic), name
    linear = source_text(PROOF / "K28LinearFactorNorm.lean")
    assert "def linearNorm (s b : ℤ) : ℤ :=\n  s ^ 3 + K28Cubic.cubA * s * b ^ 2 + K28Cubic.cubC * b ^ 3" in linear


def actual_datum(raw: int, columns):
    """Resolve a rawData list position to its actual checked Datum literal."""
    if raw in _DATUM_CACHE:
        return _DATUM_CACHE[raw]
    leaf_path, entry = raw_leaf_entry(raw)
    match = re.fullmatch(
        r"Elkies28.K28Column.ofDatum Elkies28.(K28[A-Z]\d{3}).datum(\d{3})", entry)
    assert match, (raw, entry)
    module, number = match.groups()
    path = PROOF / "roots" / f"{module}.lean"
    text = source_text(path)
    found = re.search(DATUM_RE_TEMPLATE.format(number=number), text)
    assert found, (raw, module, number)
    values = {key: int(found.group(key)) for key in ("raw", "p", "r", "t", "pp", "pe")}
    assert values["raw"] == raw and values["p"] == values["pp"] == values["pe"]
    assert columns[raw]["rationalPrime"] == values["p"]
    assert columns[raw]["label"] == f"r{values['r']}"
    assert 0 <= values["r"] < values["p"] and 0 <= values["t"] < values["p"]
    result = {
        "rawCoordinate": raw,
        "rawColumn": values["raw"],
        "datumName": f"Elkies28.{module}.datum{number}",
        "datumDefinition": relative(path),
        "rawDataEntry": leaf_path,
        "rawLeafListPosition": raw % LEAF_SIZE,
        "rawDataEntryText": entry,
        "rationalPrime": values["p"],
        "rawRoot": values["r"],
        "translatedRoot": values["t"],
        "primeProofName": f"Elkies28.{module}.prime_{values['pp']}",
        "exponentProofName": f"Elkies28.{module}.exponent_{values['pe']}",
    }
    _DATUM_CACHE[raw] = result
    return result


def actual_special(raw: int, columns):
    if raw in _SPECIAL_CACHE:
        return _SPECIAL_CACHE[raw]
    leaf_path, entry = raw_leaf_entry(raw)
    match = re.fullmatch(r"Elkies28.K28Special.column(\d{3})", entry)
    assert match and int(match[1]) == raw, (raw, entry)
    path = PROOF / "K28Special.lean"
    text = source_text(path)
    definition = re.search(
        rf"noncomputable def column{raw:03d} : Column :=\s*"
        rf"(ofPrime|qColumn|thetaColumn)\s+(\d+)\s+(\d+)", text)
    assert definition and int(definition[2]) == raw, (raw, entry)
    actual_p = int(definition[3])
    assert columns[raw]["rationalPrime"] == actual_p
    result = {"rawDataEntry": leaf_path, "rawDataEntryText": entry,
              "rawColumnName": f"Elkies28.K28Special.column{raw:03d}",
              "rawColumnDefinition": relative(path),
              "rawColumn": raw, "rationalPrime": actual_p,
              "columnConstructor": definition[1]}
    _SPECIAL_CACHE[raw] = result
    return result


def is_prime_trial(p: int) -> bool:
    """Tiny primality cross-check only for the <= 1.3M primes in this pilot."""
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    q = 3
    while q * q <= p:
        if p % q == 0:
            return False
        q += 2
    return True


def raw_norm_and_factors(a: int, b: int, entries, columns):
    s = a * C1 - b * K
    norm = s**3 + CUB_A * s * b**2 + CUB_C * b**3
    assert norm != 0
    absolute = abs(norm)
    remaining = absolute
    divided = {}
    # This is not general integer factorization: divide only by rational primes
    # explicitly carried by the actual raw support.  A non-unit residual is an
    # obstacle and is never omitted from the certificate.
    for entry in entries:
        p = columns[entry["rawCoordinate"]]["rationalPrime"]
        if p in divided:
            continue
        e = 0
        while remaining % p == 0:
            remaining //= p
            e += 1
        divided[p] = e
    factors = [{"rationalPrime": p, "multiplicity": e,
                "primeDivisorExactPower": p**e}
               for p, e in sorted(divided.items()) if e]
    product = math.prod(item["primeDivisorExactPower"] for item in factors)
    return s, norm, remaining, factors, product


def certified_occurrences(pivot_rows, residual_rows, source_row: int):
    occurrences = []
    for k, value in enumerate(pivot_rows):
        if value == source_row:
            occurrences.append({"family": "pivot", "candidateK": k,
                                "sourceRow": value})
    for j, value in enumerate(residual_rows):
        if value == source_row:
            occurrences.append({"family": "residual", "candidateK": PIVOT_COUNT + j,
                                "residualIndex": j, "sourceRow": value})
    return occurrences


def build_record(source_row: int, producer, entries, keep_inverse, columns,
                 occurrences):
    a, b = producer["producerMetadata"][:2]
    s, norm, residual, factors, factor_product = raw_norm_and_factors(a, b, entries, columns)
    entry_by_prime = {p: item["multiplicity"] for p, item in
                      ((x["rationalPrime"], x) for x in factors)}
    obstacles = []
    support = []
    selected = []

    for entry in entries:
        raw = entry["rawCoordinate"]
        p = columns[raw]["rationalPrime"]
        retained = keep_inverse.get(raw)
        item = dict(entry)
        item.update({"rationalPrime": p,
                     "rawColumnLabel": columns[raw]["label"],
                     "retainedCoordinate": retained,
                     "normMultiplicity": entry_by_prime.get(p, 0)})
        if p in SMALL_NINE:
            item["supportClass"] = "small_rational"
            item["smallRationalEvidence"] = {
                "rawDataColumnRationalPrime": p,
                "smallNineMember": True,
                "laterLeanRoute": "below(rawPrime raw) = p followed by primeCharacter_eq_zero_of_smallRationalPrime",
            }
            if raw < 15:
                item.update(actual_special(raw, columns))
            else:
                # A small-prime root datum, if one occurs in another pilot row,
                # remains real data rather than an unnamed positional claim.
                item["datum"] = actual_datum(raw, columns)
        else:
            item["supportClass"] = "selected"
            try:
                datum = actual_datum(raw, columns)
            except Exception as exc:
                obstacles.append({"rawCoordinate": raw,
                                  "obstacle": f"actual Datum resolution failed: {exc}"})
                item["supportClass"] = "unresolved"
                support.append(item)
                continue
            item["datum"] = datum
            assert datum["rationalPrime"] == p
            r, t = datum["rawRoot"], datum["translatedRoot"]
            root_remainder = (a + b * r) % p
            multiplicity = entry_by_prime.get(p, 0)
            checks = {
                "rawColumnBound": raw < RAW,
                "notPDividesB": b % p != 0,
                "bModP": b % p,
                "rootCongruenceRemainder": root_remainder,
                "rootCongruenceExactNumerator": a + b * r,
                "rootCongruenceQuotient": (a + b * r) // p if root_remainder == 0 else None,
                "pDividesAlgebraicNormNatAbs": norm % p == 0,
                "absoluteNormDivisibilityQuotient": abs(norm) // p if norm % p == 0 else None,
                "pToMultiplicityPlusOneDoesNotDivideAlgebraicNormNatAbs": norm % p ** (multiplicity + 1) != 0,
                "c1ResidueNonzero": C1 % p != 0,
                "modelChangeRemainder": (-C1 * r - K - t) % p,
                "translatedMonicRootRemainder": (t**3 + CUB_A * t + CUB_C) % p,
                "externalTrialDivisionPrime": is_prime_trial(p),
                "certOfDatumFieldsRetained": [
                    "original.rawColumn < 92945", "hp", "hrt", "hc1", "hpExp", "ht"
                ],
            }
            item["selectedDatumChecks"] = checks
            item["expectedRawPrincipalExponentFromNormAtom"] = entry_by_prime.get(p, 0)
            item["decodedCoefficientMatchesNormAtom"] = (
                entry["signedCoefficient"] == item["expectedRawPrincipalExponentFromNormAtom"])
            item["coefficientEvidenceDisclaimer"] = (
                "Exact signed-integer valuation comparison target only; no mod-2 parity argument proves a whole-row relation")
            if retained is None:
                obstacles.append({"rawCoordinate": raw, "rationalPrime": p,
                                  "signedCoefficient": entry["signedCoefficient"],
                                  "obstacle": "non-small deleted raw coordinate has no selected keep/datum contribution proof"})
            if root_remainder != 0:
                obstacles.append({"rawCoordinate": raw, "rationalPrime": p,
                                  "obstacle": f"a+b*rawRoot has nonzero remainder {root_remainder}"})
            if b % p == 0:
                obstacles.append({"rawCoordinate": raw, "rationalPrime": p,
                                  "obstacle": "selected rational prime divides b"})
            if norm % p != 0:
                obstacles.append({"rawCoordinate": raw, "rationalPrime": p,
                                  "obstacle": "selected rational prime does not divide scaled algebraic norm"})
            if checks["modelChangeRemainder"] != 0 or checks["translatedMonicRootRemainder"] != 0:
                obstacles.append({"rawCoordinate": raw, "rationalPrime": p,
                                  "obstacle": "literal Datum model-change or translated-root arithmetic failed"})
            if not item["decodedCoefficientMatchesNormAtom"]:
                obstacles.append({"rawCoordinate": raw, "rationalPrime": p,
                                  "decodedCoefficient": entry["signedCoefficient"],
                                  "normAtomExponent": item["expectedRawPrincipalExponentFromNormAtom"],
                                  "obstacle": "selected signed coefficient differs from valuation-atom expectation"})
            if retained is not None:
                selected.append(item)
        support.append(item)

    selected_primes = [x["rationalPrime"] for x in selected]
    distinct_selected_primes = len(selected_primes) == len(set(selected_primes))
    for factor in factors:
        p = factor["rationalPrime"]
        if p in C1_FACTORS:
            factor["class"] = "c1"
            factor["c1Multiplicity"] = C1_FACTORS[p]
        elif p in {3, 48463}:
            factor["class"] = "small_other"
        elif p in selected_primes:
            factor["class"] = "selected"
            factor["selectedRawCoordinates"] = [
                x["rawCoordinate"] for x in selected if x["rationalPrime"] == p]
        else:
            factor["class"] = "unclassified"
            obstacles.append({"rationalPrime": p, "multiplicity": factor["multiplicity"],
                              "obstacle": "norm factor is neither c1, small_other, nor locally selected"})
        factor["externalTrialDivisionPrime"] = is_prime_trial(p)
        assert factor["externalTrialDivisionPrime"]

    if residual != 1:
        obstacles.append({"residualCofactor": residual,
                          "obstacle": "non-unit cofactor remains after division by every distinct raw-support prime"})
    if factor_product != abs(norm):
        obstacles.append({"factorProduct": factor_product, "absoluteNorm": abs(norm),
                          "obstacle": "literal prime-power product does not equal absolute norm"})
    if not selected:
        obstacles.append({"obstacle": "no non-small selected coordinates"})
    if not distinct_selected_primes:
        obstacles.append({"obstacle": "selected rational primes are not pairwise distinct; no local injectivity certificate inferred"})

    factor_expression = " * ".join(
        f"{x['rationalPrime']}^{x['multiplicity']}" for x in factors)
    record = {
        "discoveryStatus": "external exact data only; not a Lean row theorem",
        "sourceRowTested": source_row,
        **producer,
        "naturalCertifiedFamilyOccurrences": occurrences,
        "a": a,
        "b": b,
        "aIsNonzeroOrBIsNonzero": a != 0 or b != 0,
        "scaledRawDefinition": "scaledRaw a b = (a*c1 - b*k : 𝓞 K28Cubic.K) - b*theta",
        "scaledNumeratorS": s,
        "scaledNumeratorEquality": f"{a}*{C1} - {b}*{K} = {s}",
        "normConstants": {"c1": C1, "k": K, "cubA": CUB_A, "cubC": CUB_C},
        "normFormula": "linearNorm(s,b) = s^3 + cubA*s*b^2 + cubC*b^3; norm_sub_mul_theta connects this to the actual K28 algebraic norm",
        "algebraicNorm": norm,
        "normSign": -1 if norm < 0 else 1,
        "absoluteNorm": abs(norm),
        "remainingCofactor": residual,
        "factorProduct": factor_product,
        "absoluteNormFactorization": factors,
        "factorizationComplete": residual == 1 and factor_product == abs(norm)
                                  and all(x["class"] != "unclassified" for x in factors),
        "leanCheckableIntegerLiterals": {
            "linearNormEquality": f"linearNorm ({s}) ({b}) = ({norm})",
            "absoluteProductEquality": f"{abs(norm)} = {factor_expression}",
            "intendedAlgebraicNormEquality": f"Algebra.norm ℤ (scaledRaw ({a}) ({b})) = ({norm})",
            "status": "literal discovery targets; these strings are not compiled Lean theorems",
        },
        "rawCSR": {
            "decode": "FullData.rowCode i; count = code mod 131072; each little-endian word in base 131072*32; field,col = word div/mod 131072; signed(field) = (-1)^(field mod 2)*(field div 2)",
            "entryCount": len(entries),
            "entries": support,
        },
        "deletedRawCoordinates": [x for x in support if x["retainedCoordinate"] is None],
        "selectedDatumCoordinates": selected,
        "locallySupportedInjectivityEvidence": {
            "pairwiseDistinctRationalPrimes": distinct_selected_primes,
            "method": "only for this finite family: below_datum(d)=d.rationalPrime; no global rawPrime or ordinaryPrime injectivity assumption",
        },
        "unaccountedNonzeroDecodedEntries": [
            {"rawCoordinate": x["rawCoordinate"],
             "signedCoefficient": x["signedCoefficient"],
             "supportClass": x["supportClass"]}
            for x in support
            if x["supportClass"] not in {"small_rational", "selected"}
        ],
        "obstacles": obstacles,
        "candidateAcceptedForSmallPilot": not obstacles and residual == 1 and factor_product == abs(norm),
    }
    return record


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-candidates", type=int, default=10)
    parser.add_argument("--out", type=Path, default=HERE.parent / "pilot.json")
    parser.add_argument("--count-out", type=Path,
                        default=HERE.parent / "metadata" / "count.json")
    args = parser.parse_args()
    assert 2 <= args.max_candidates <= 10
    assert __debug__, "run without Python optimization: asserts are validation checks"

    verify_norm_definition()
    scan_indices = list(range(args.max_candidates))
    codes = packed_slots(FULL / "Payload.lean", "rowCodePage", ROWS, 16, 586,
                         scan_indices)
    keep = packed_slots(FULL / "Projection.lean", "keepCodePage", RETAINED, 64, 17)
    assert len(set(keep)) == RETAINED and all(0 <= c < RAW for c in keep)
    keep_inverse = {raw: retained for retained, raw in enumerate(keep)}
    pivot_rows = packed_slots(PROOF / "KrylovData" / "Tables" / "PivotRow.lean",
                              "pivotRowPage", PIVOT_COUNT, 64, 18)
    residual_rows = packed_slots(PROOF / "KrylovData" / "Tables" / "ResidualRow.lean",
                                 "residualRowPage", RESIDUAL_COUNT, 64, 18)
    assert all(0 <= i < ROWS for i in pivot_rows + residual_rows)

    columns = column_data()
    producers = relation_inputs(args.max_candidates)
    decoded = {i: decode_raw_row(codes[i], i) for i in scan_indices}
    occurrences = {i: certified_occurrences(pivot_rows, residual_rows, i)
                   for i in scan_indices}

    control = build_record(0, producers[0], decoded[0], keep_inverse, columns,
                           occurrences[0])
    assert control["a"] == -14793034398038 and control["b"] == 3
    assert control["candidateAcceptedForSmallPilot"], control["obstacles"]

    # Prefer actual pivot/residual rows; never interpret table position k as a
    # matrix row.  The source row i remains explicit in every candidate record.
    search_order = [i for i in scan_indices[1:] if occurrences[i]] + [
        i for i in scan_indices[1:] if not occurrences[i]]
    attempts = []
    second = None
    for i in search_order:
        record = build_record(i, producers[i], decoded[i], keep_inverse, columns,
                              occurrences[i])
        if record["candidateAcceptedForSmallPilot"]:
            second = record
            attempts.append({"sourceRow": i, "accepted": True,
                             "naturalCertifiedFamilyOccurrences": occurrences[i]})
            break
        attempts.append({"sourceRow": i, "accepted": False,
                         "naturalCertifiedFamilyOccurrences": occurrences[i],
                         "obstacles": record["obstacles"],
                         "remainingCofactor": record["remainingCofactor"],
                         "rawEntryCount": len(decoded[i])})
    assert second is not None, f"no second candidate; attempts={attempts}"

    hashes = {relative(path): hashlib.sha256(path.read_bytes()).hexdigest()
              for path in sorted(USED_SOURCES)}
    result = {
        "schema": "elkies28.row-cert-data.small-pilot.v1",
        "scope": {
            "externalDiscoveryOnly": True,
            "leanCertifiedWholeRow": False,
            "scanLimit": args.max_candidates,
            "searchOrderAfterPositiveControl": search_order,
            "attempts": attempts,
            "noGlobalRawEqualsRetained": True,
            "noGlobalRawPrimeInjectivity": True,
            "noClassGroupBDFOrShortIdealComputation": True,
        },
        "row0PositiveControl": control,
        "secondNonScalarCandidate": second,
        "remainingLeanSemanticProofObligations": [
            "For each tested matrix row i, compile and prove the literal decode 131072 32 (FullData.rowCode i) = es; RelationInput is producer discovery, not a semantic row identification.",
            "Compile and prove each exact FullData.keep retained=raw equality, resolve the selected rawData leaf membership, and derive ordinaryPrime retained = datum.primeIdeal using rawPrime_ofDatum_of_mem; do not infer raw=retained globally.",
            "From the recorded norm literal and K28LinearFactorNorm.norm_sub_mul_theta, prove both Algebra.norm ℤ (scaledRaw a b) = norm and (Ideal.span {scaledRaw a b}).absNorm = N, retaining the displayed sign and natAbs.",
            "Generate hmem, hb, hr and hdvd at every selected datum, with the datum's hp/hrt/hc1/hpExp/ht retained through certOfDatum; then apply the actual scaledRaw membership and valuation atoms, not primality of a numerical label alone.",
            "Prove finite selected-prime injectivity from actual datum prime ideals and pairwise distinct below-rational primes (d.primeIdeal_mem/behaviour above p); no global raw-prime injectivity is inferred.",
            "Prove hcover for the exact N from the complete literal factorization and primality of its displayed factors: c1 factors or SmallNine (including 3 or 48463 when present) or a selected datum; a nonzero cofactor/unclassified factor defeats use.",
            "Prove hselected_coeff as signed integer equalities using rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit, the selected norm valuation atoms, and p∤c1 at selected primes; no parity-only substitution is allowed.",
            "Prove hsmall for every nonzero raw coordinate outside the selected keep coordinates by its actual rawData/below-prime SmallNine certificate, including any nonzero deleted coordinates; deletion itself proves no vanishing.",
            "Only after all obligations above may the audited Amod_mulVec_characterEvaluation_of_decoded_sparse_row be instantiated to the claimed whole-row statement ∀χ, Amod.mulVec (characterEvaluation χ) i = 0.",
        ],
        "inputSha256": hashes,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8")
    count = {
        "externalDiscoveryOnly": True,
        "candidateKIsNotSourceRowI": True,
        "pivotRowsDecoded": len(pivot_rows),
        "residualRowsDecoded": len(residual_rows),
        "relevantRowCount": len(pivot_rows) + len(residual_rows),
        "sourceCandidatesScannedThrough": attempts[-1]["sourceRow"],
        "successfulSourceRows": [0, second["sourceRowTested"]],
        "row0NaturalOccurrences": occurrences[0],
        "secondCandidateNaturalOccurrences": occurrences[second["sourceRowTested"]],
        "secondCandidateK": [x["candidateK"] for x in occurrences[second["sourceRowTested"]]],
        "secondSourceRowI": second["sourceRowTested"],
        "attempts": attempts,
        "remark": "Decoded metadata/counts are external discovery, not Lean certification; absence from these tables is not a semantic row claim.",
    }
    args.count_out.parent.mkdir(parents=True, exist_ok=True)
    args.count_out.write_text(json.dumps(count, indent=2, ensure_ascii=False) + "\n",
                              encoding="utf-8")
    print(json.dumps({
        "row0Control": "pass",
        "secondSourceRow": second["sourceRowTested"],
        "a": second["a"], "b": second["b"],
        "selectedCount": len(second["selectedDatumCoordinates"]),
        "normFactorCount": len(second["absoluteNormFactorization"]),
        "deletedRawCoordinateCount": len(second["deletedRawCoordinates"]),
        "normFactorizationComplete": second["factorizationComplete"],
        "candidateK": count["secondCandidateK"],
        "output": str(args.out), "countOutput": str(args.count_out),
        "caveat": "external discovery only; no Lean whole-row theorem established",
    }, indent=2))


if __name__ == "__main__":
    main()
