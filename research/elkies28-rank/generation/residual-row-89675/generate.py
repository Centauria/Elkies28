#!/usr/bin/env python3
"""Local cloned generator/verifier for exactly residual source row 89675.

Cloned and narrowed from residual-relation-batch/worker-a/pilot.py.  It replays
all selected data from the actual packed/raw sources, imports only fixed-size
bit/integer parsers from row-cert-data/generate.py, compares the complete record
with the lead-replayed pilot record, and only then renders the local Lean proof.
There is no factorization beyond division by primes already in the decoded row,
no GF(2) work, no class computation, and no Lean invocation in this script.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import time

HERE = Path(__file__).resolve()
OUT = HERE.parent
ROOT = HERE.parents[4]
PROOF = ROOT / "proof"
DATA = ROOT / "research" / "elkies28-rank" / "data"
FULL = PROOF / "FullData"
FROZEN_DIR = ROOT / "research" / "elkies28-rank" / "generation" / "row-cert-data"
PILOT = ROOT / "research" / "elkies28-rank" / "generation" / "residual-relation-batch" / "worker-a" / "pilot.json"
TEMPLATE = PROOF / "K28ResidualRow109300.lean"
SOURCE = 89675
RESIDUAL_INDEX = 3
CERTIFIED_POSITION = 83421
SELECTED_K = 2
TARGET = PROOF / "K28ResidualRow89675.lean"

sys.path.insert(0, str(FROZEN_DIR))
import generate as frozen  # noqa: E402


def relative(path: Path) -> str:
    return path.relative_to(ROOT).as_posix()


def target_relation_input(source: int) -> dict:
    """Read the actual producer line, stopping immediately after its target."""
    path = DATA / "RelationInput.txt"
    frozen.USED_SOURCES.add(path)
    with path.open(encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, start=1):
            if line_number == source + 1:
                metadata = ast.literal_eval(line.strip())
                assert isinstance(metadata, list) and len(metadata) == 4
                assert all(isinstance(x, int) for x in metadata)
                assert line.endswith("\n")
                return {"relationInputLine": line_number,
                        "relationInputLiteral": line.rstrip("\r\n"),
                        "producerMetadata": metadata}
    raise AssertionError(f"missing producer line for {source}")


def targeted_columns(raw_coordinates: set[int]) -> dict[int, dict]:
    """Read only through the largest support coordinate of Columns.txt."""
    path = DATA / "Columns.txt"
    frozen.USED_SOURCES.add(path)
    wanted = set(raw_coordinates)
    result: dict[int, dict] = {}
    maximum = max(wanted)
    with path.open(encoding="utf-8") as handle:
        for raw, line in enumerate(handle):
            if raw in wanted:
                raw_text, prime_text, label = line.split()
                assert int(raw_text) == raw
                result[raw] = {"rationalPrime": int(prime_text), "label": label,
                               "columnsLiteral": line.rstrip("\r\n")}
            if raw >= maximum:
                break
    assert wanted == set(result)
    return result


def targeted_keep_inverse(raw_coordinates: set[int]) -> tuple[dict[int, int | None], list[dict]]:
    """Resolve invCode(raw), then independently confirm keep(invCode(raw))."""
    raws = sorted(raw_coordinates)
    inverse = frozen.packed_slots(FULL / "Projection.lean", "invCodePage",
                                 frozen.RAW, 64, 17, raws)
    retained_slots = sorted({inverse[r] for r in raws if inverse[r] < frozen.RETAINED})
    confirm = frozen.packed_slots(FULL / "Projection.lean", "keepCodePage",
                                 frozen.RETAINED, 64, 17, retained_slots)
    result: dict[int, int | None] = {}
    evidence = []
    for raw in raws:
        retained = inverse[raw]
        assert 0 <= retained <= frozen.RETAINED
        if retained == frozen.RETAINED:
            actual = None
            checked_keep = None
        else:
            checked_keep = confirm[retained]
            assert checked_keep == raw
            actual = retained
        result[raw] = actual
        evidence.append({"rawCoordinate": raw, "invCode": retained,
                         "deletedSentinel": retained == frozen.RETAINED,
                         "retainedCoordinate": actual,
                         "keepAtInvCode": checked_keep,
                         "roundTripExact": actual is None or checked_keep == raw})
    return result, evidence


def trial_prime(p: int) -> bool:
    """Deterministic trial division independent of the frozen primality loop."""
    if p < 2:
        return False
    if p % 2 == 0:
        return p == 2
    if p % 3 == 0:
        return p == 3
    q, step = 5, 2
    while q * q <= p:
        if p % q == 0:
            return False
        q, step = q + step, 6 - step
    return True


def enrich_record(record: dict, keep_inverse: dict[int, int | None]) -> dict:
    """Cloned Worker-A exact signed-norm and support completion checks."""
    entries = record["rawCSR"]["entries"]
    assert entries and record["sourceRowTested"] == SOURCE < 133640
    assert record["aIsNonzeroOrBIsNonzero"]
    norm, sign = record["algebraicNorm"], record["normSign"]
    product = record["factorProduct"]
    assert norm != 0 and sign in {-1, 1} and norm == sign * record["absoluteNorm"]
    factors = record["absoluteNormFactorization"]
    factor_by_prime = {x["rationalPrime"]: x for x in factors}
    assert len(factor_by_prime) == len(factors)
    assert math.prod(x["primeDivisorExactPower"] for x in factors) == product == abs(norm)
    assert all(x["multiplicity"] >= 1 for x in factors)
    assert all(x["primeDivisorExactPower"] == x["rationalPrime"] ** x["multiplicity"]
               for x in factors)
    assert all(trial_prime(x["rationalPrime"]) for x in factors)
    for entry in entries:
        p, raw = entry["rationalPrime"], entry["rawCoordinate"]
        assert trial_prime(p)
        entry["exactTrialDivisionPrimality"] = True
        assert keep_inverse[raw] == entry["retainedCoordinate"]
        if entry["supportClass"] == "small_rational":
            assert p in frozen.SMALL_NINE and entry["smallRationalEvidence"]["smallNineMember"]
            assert "datum" in entry or "rawColumnDefinition" in entry
        elif entry["supportClass"] == "selected":
            assert entry["retainedCoordinate"] is not None
            checks = entry["selectedDatumChecks"]
            assert checks["rawColumnBound"] and checks["notPDividesB"]
            assert checks["rootCongruenceRemainder"] == 0
            assert checks["rootCongruenceExactNumerator"] == record["a"] + record["b"] * entry["datum"]["rawRoot"]
            assert checks["rootCongruenceExactNumerator"] == p * checks["rootCongruenceQuotient"]
            assert checks["pDividesAlgebraicNormNatAbs"]
            assert abs(norm) == p * checks["absoluteNormDivisibilityQuotient"]
            multiplicity = factor_by_prime[p]["multiplicity"]
            assert multiplicity == entry["normMultiplicity"]
            assert norm % p**(multiplicity + 1) != 0
            assert checks["pToMultiplicityPlusOneDoesNotDivideAlgebraicNormNatAbs"]
            assert checks["modelChangeRemainder"] == 0
            assert checks["translatedMonicRootRemainder"] == 0
            assert checks["c1ResidueNonzero"]
            assert checks["externalTrialDivisionPrime"]
            assert entry["expectedRawPrincipalExponentFromNormAtom"] == multiplicity
            assert entry["decodedCoefficientMatchesNormAtom"]
    selected = record["selectedDatumCoordinates"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    assert selected and len(entries) == len(selected) + len(small)
    assert len({x["rationalPrime"] for x in selected}) == len(selected)
    for factor in factors:
        p = factor["rationalPrime"]
        if factor["class"] == "c1":
            assert p in frozen.C1_FACTORS and frozen.C1 % p == 0
        elif factor["class"] == "small_other":
            assert p in {3, 48463} and p in frozen.SMALL_NINE
        elif factor["class"] == "selected":
            assert p in {x["rationalPrime"] for x in selected}
        else:
            raise AssertionError(f"unclassified factor {p}")
    record["exactSignedNormProduct"] = {
        "algebraicNorm": norm, "normSign": sign, "absoluteNorm": abs(norm),
        "primePowerProduct": product, "signedReconstructionExact": norm == sign * product,
        "idealAbsNormTarget": abs(norm),
        "meaning": "linearNorm of actual scaledRaw a,b; absolute value is the intended ideal-span absNorm literal"}
    record["outsideCancellationExactData"] = {
        "remainingCofactor": record["remainingCofactor"],
        "factorProductEqualsAbsoluteNorm": product == abs(norm),
        "everyPrimeFactorExactlyChecked": True, "everyFactorClassified": True,
        "coverClasses": ["c1", "small_other", "selected"],
        "selectedPrimesPairwiseDistinct": True,
        "smallNineSupportCoordinates": [x["rawCoordinate"] for x in small]}
    record["localizedFiniteSupportExactData"] = {
        "schema": "same literal hypotheses as Amod_mulVec_characterEvaluation_of_finite_bad_support",
        "nonzeroRawCSREntries": len(entries), "selectedCount": len(selected),
        "smallNineCount": len(small), "deletedNonzeroCount": len(record["deletedRawCoordinates"]),
        "unaccountedEntries": record["unaccountedNonzeroDecodedEntries"],
        "status": "independently rebuilt exact data; Lean validation is recorded separately"}
    record["acceptedExactData"] = bool(record["candidateAcceptedForSmallPilot"])
    assert record["acceptedExactData"] == (not record["obstacles"] and record["remainingCofactor"] == 1
                                           and record["factorizationComplete"])
    return record


def independent_check(record: dict, keep_evidence: dict[int, dict], hashes: dict[str, str]) -> None:
    """Second integer pass, not calling the frozen record builder/enrichment."""
    assert record["sourceRowTested"] == SOURCE and record["acceptedExactData"]
    a, b = record["a"], record["b"]
    assert a != 0 or b != 0
    c1, k = record["normConstants"]["c1"], record["normConstants"]["k"]
    cub_a, cub_c = record["normConstants"]["cubA"], record["normConstants"]["cubC"]
    assert (c1, k, cub_a, cub_c) == (frozen.C1, frozen.K, frozen.CUB_A, frozen.CUB_C)
    s = a*c1 - b*k
    norm = s**3 + cub_a*s*b**2 + cub_c*b**3
    assert s == record["scaledNumeratorS"] and norm == record["algebraicNorm"] != 0
    assert record["normSign"] == (-1 if norm < 0 else 1)
    assert abs(norm) == record["absoluteNorm"] == record["factorProduct"]
    assert record["remainingCofactor"] == 1 and record["factorizationComplete"]
    factor_map: dict[int, int] = {}
    for factor in record["absoluteNormFactorization"]:
        p, e = factor["rationalPrime"], factor["multiplicity"]
        assert p not in factor_map and e >= 1 and trial_prime(p)
        assert p**e == factor["primeDivisorExactPower"]
        assert abs(norm) % p**e == 0 and abs(norm) % p**(e+1) != 0
        assert factor["class"] in {"c1", "small_other", "selected"}
        factor_map[p] = e
    assert math.prod(p**e for p, e in factor_map.items()) == abs(norm)
    entries = record["rawCSR"]["entries"]
    assert entries == sorted(entries, key=lambda x: x["rawCoordinate"])
    assert len({x["rawCoordinate"] for x in entries}) == len(entries)
    selected, small = [], []
    for entry in entries:
        raw, field, coefficient = entry["rawCoordinate"], entry["signedField"], entry["signedCoefficient"]
        p = entry["rationalPrime"]
        assert 0 <= raw < frozen.RAW and coefficient != 0 and trial_prime(p)
        assert field == 2*abs(coefficient) + (coefficient < 0)
        assert entry["normMultiplicity"] == factor_map.get(p, 0)
        evidence = keep_evidence[raw]
        assert evidence["keepAtInvCode"] == raw or evidence["deletedSentinel"]
        assert evidence["retainedCoordinate"] == entry["retainedCoordinate"]
        leaf_path = entry.get("datum", entry)["rawDataEntry"]
        assert leaf_path in hashes
        if entry["supportClass"] == "small_rational":
            assert p in frozen.SMALL_NINE
            small.append(entry)
            if "datum" in entry:
                assert entry["datum"]["datumDefinition"] in hashes
            else:
                assert entry["rawColumnDefinition"] in hashes
            continue
        assert entry["supportClass"] == "selected" and entry["retainedCoordinate"] is not None
        selected.append(entry)
        datum = entry["datum"]
        r, t = datum["rawRoot"], datum["translatedRoot"]
        assert datum["rawCoordinate"] == datum["rawColumn"] == raw
        assert datum["rationalPrime"] == p and datum["rawLeafListPosition"] == raw % 200
        assert datum["datumDefinition"] in hashes and datum["rawDataEntry"] in hashes
        assert p not in frozen.SMALL_NINE and b % p != 0 and c1 % p != 0
        assert (a+b*r) % p == 0 and (-c1*r-k-t) % p == 0
        assert (t**3+cub_a*t+cub_c) % p == 0
        assert coefficient == factor_map[p] == entry["expectedRawPrincipalExponentFromNormAtom"]
    assert selected == record["selectedDatumCoordinates"] and selected
    assert len({x["rationalPrime"] for x in selected}) == len(selected)
    assert not record["obstacles"] and not record["unaccountedNonzeroDecodedEntries"]
    assert len(entries) == len(selected) + len(small)
    occurrence = record["naturalCertifiedFamilyOccurrences"]
    assert occurrence == [{"family": "residual", "candidateK": CERTIFIED_POSITION,
                           "residualIndex": RESIDUAL_INDEX, "sourceRow": SOURCE,
                           "selectedK": SELECTED_K}]


def source_hashes() -> dict[str, str]:
    return {relative(path): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(frozen.USED_SOURCES)}


def vec(values: list[object]) -> str:
    return "![" + ", ".join(str(x) for x in values) + "]"


def replace_block(text: str, start: str, end: str, replacement: str) -> str:
    assert text.count(start) == 1, start
    assert text.count(end) == 1, end
    before, tail = text.split(start, 1)
    _, after = tail.split(end, 1)
    return before + replacement.rstrip() + "\n\n" + end + after


def render_prime_cover(record: dict) -> str:
    factors = record["absoluteNormFactorization"]
    primes = [x["rationalPrime"] for x in factors]
    disjunction = " ∨\n      ".join(f"p = {p}" for p in primes)
    pow_lines = "\n".join(
        f"      prime_dvd_pow_eq hp (q := {x['rationalPrime']}) (n := {x['multiplicity']}) (by norm_num) (by decide),"
        for x in factors)
    prime_lines = "\n".join(
        f"      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {p})," for p in primes)
    rcases = " | ".join(["rfl"] * len(primes))
    branches = []
    selected = record["selectedDatumCoordinates"]
    for p in primes:
        factor = next(x for x in factors if x["rationalPrime"] == p)
        if factor["class"] == "c1":
            branches.append("  · exact Or.inl (hc.mpr (by norm_num))")
        elif factor["class"] == "small_other":
            assert p == 3
            branches.append("  · exact Or.inr (Or.inl rfl)")
        else:
            matches = [j for j, x in enumerate(selected) if x["rationalPrime"] == p]
            assert len(matches) == 1
            j = matches[0]
            branches.append(
                f"  · exact Or.inr (Or.inr ⟨{j}, by rw [datum_prime]; norm_num [residualRow89675RationalPrime]⟩)")
    return f'''private theorem prime_cover (p : ℕ) (hp : p.Prime) (h : p ∣ residualRow89675NormNat) :
    p ∣ K28Cubic.c1.natAbs ∨ p = 3 ∨ ∃ i, p = (residualRow89675Datum i).rationalPrime := by
  have hc : p ∣ K28Cubic.c1.natAbs ↔
      p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    have hf : K28Cubic.c1.natAbs = 2^10 * 5^3 * 7^2 * 11^1 * 13^2 * 17^2 * 19^1 := by decide
    rw [hf]
    simpa only [hp.dvd_mul,
      prime_dvd_pow_eq hp (q := 2) (n := 10) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 5) (n := 3) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 7) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 11) (n := 1) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 13) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 17) (n := 2) (by norm_num) (by decide),
      prime_dvd_pow_eq hp (q := 19) (n := 1) (by norm_num) (by decide), or_assoc]
  have hfactor : {disjunction} := by
    simpa only [
      residualRow89675NormNat,
      hp.dvd_mul,
{pow_lines}
{prime_lines[:-1]}, or_assoc] using h
  rcases hfactor with {rcases}
{chr(10).join(branches)}'''


def render_support(entries: list[dict], selected: list[dict], small: list[dict]) -> str:
    by_raw = {}
    for j, entry in enumerate(small):
        by_raw[entry["rawCoordinate"]] = ("small", j)
    for j, entry in enumerate(selected):
        assert entry["rawCoordinate"] not in by_raw
        by_raw[entry["rawCoordinate"]] = ("selected", j)
    assert set(by_raw) == {x["rawCoordinate"] for x in entries}
    rcases = " | ".join(["rfl"] * len(entries))
    branches = []
    for entry in entries:
        kind, j = by_raw[entry["rawCoordinate"]]
        if kind == "small":
            branches.append(f"  · exact Or.inr ⟨{j}, rfl⟩")
        else:
            branches.append(f"  · refine Or.inl ⟨{j}, ?_⟩\n    rw [keep_eq ({j} : Fin {len(selected)})]; rfl")
    return f'''private theorem residualRow89675Entries_support : ∀ e ∈ residualRow89675Entries,
    (∃ j, e.1 = (FullData.keep (residualRow89675Retained j)).val) ∨
      (∃ j, e.1 = (residualRow89675Bad j).val) := by
  intro e he
  simp only [residualRow89675Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with {rcases}
{chr(10).join(branches)}'''


def render_proof(record: dict) -> str:
    """Clone the reviewed successful template, replacing every row-specific block."""
    text = frozen.source_text(TEMPLATE)
    text = text.replace("109301", "89676").replace("109300", "89675")
    text = text.replace("83436", "83421").replace("residual slot 18", "residual slot 3")
    text = text.replace("residualRow 18 = 89675", "residualRow 3 = 89675")
    entries = record["rawCSR"]["entries"]
    selected = record["selectedDatumCoordinates"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    assert (len(entries), len(selected), len(small)) == (21, 13, 8)
    old_doc = """Its 23 nonzero decoded raw entries are partitioned into 9 explicit
SmallNine entries and 14 selected root datums.  Every selected signed coefficient
is identified with the exact raw principal valuation, not merely with its parity."""
    new_doc = f"""Its {len(entries)} nonzero decoded raw entries are partitioned into {len(small)} explicit
SmallNine entries and {len(selected)} selected root datums.  Every selected signed coefficient
is identified with the exact raw principal valuation, not merely with its parity."""
    assert old_doc in text
    text = text.replace(old_doc, new_doc)
    sign_word = "negative" if record["normSign"] == -1 else "positive"
    text = text.replace("The algebraic norm is negative; its literal sign is retained below.",
                        f"The algebraic norm is {sign_word}; its literal sign is retained below.")
    replacements = [
        ("private def residualA", "private theorem habResidual",
         f"private def residualA : ℤ := {record['a']}\nprivate def residualB : ℤ := {record['b']}\n"),
        ("private def residualRow89675Entries", "/-- Actual raw coordinates",
         "private def residualRow89675Entries : List Entry :=\n  [" +
         ", ".join(f"({x['rawCoordinate']},{x['signedField']})" for x in entries) + "]\n"),
        ("def residualRow89675RawCoord", "/-- Actual retained coordinates",
         f"def residualRow89675RawCoord : Fin {len(selected)} → Fin 92945 :=\n  " +
         vec([x["rawCoordinate"] for x in selected]) + "\n"),
        ("def residualRow89675Retained", "/-- Actual root-labelled raw datums",
         f"def residualRow89675Retained : Fin {len(selected)} → Fin 92638 :=\n  " +
         vec([x["retainedCoordinate"] for x in selected]) + "\n"),
        ("def residualRow89675Datum", "/-- Exact pairwise-distinct selected rational primes.",
         f"def residualRow89675Datum : Fin {len(selected)} → Datum :=\n  " +
         vec([x["datum"]["datumName"] for x in selected]) + "\n"),
        ("private def residualRow89675RationalPrime", "/-- Exact complete absolute ideal norm",
         f"private def residualRow89675RationalPrime : Fin {len(selected)} → ℕ :=\n  " +
         vec([x["rationalPrime"] for x in selected]) + "\n"),
        ("private def residualRow89675NormNat", "private def residualRowIntegral",
         "private def residualRow89675NormNat : ℕ :=\n  " + " * ".join(
             f"{x['rationalPrime']}^{x['multiplicity']}" for x in record["absoluteNormFactorization"]) + "\n"),
        ("private def residualExponent", "private theorem raw_at_cert",
         f"private def residualExponent : Fin {len(selected)} → ℕ :=\n  " +
         vec([x["expectedRawPrincipalExponentFromNormAtom"] for x in selected]) + "\n"),
        ("private def residualRow89675Bad :", "private theorem residualRow89675Bad_certified",
         f"private def residualRow89675Bad : Fin {len(small)} → Fin 92945 :=\n  " +
         vec([x["rawCoordinate"] for x in small]) + "\n" +
         f"private def residualRow89675BadPrime : Fin {len(small)} → ℕ :=\n  " +
         vec([x["rationalPrime"] for x in small]) + "\n")]
    for start, end, replacement in replacements:
        text = replace_block(text, start, end, replacement)
    # Fin dimensions in the generic proofs are row data too; use whole tokens so
    # fixed dimensions such as Fin 149155 and Fin 92945 cannot be corrupted.
    text = re.sub(r"\bFin 14\b", f"Fin {len(selected)}", text)
    text = re.sub(r"\bFin 9\b", f"Fin {len(small)}", text)
    text = text.replace("Exact 23-entry signed-field", f"Exact {len(entries)}-entry signed-field")
    text = text.replace("14 selected non-small factors", f"{len(selected)} selected non-small factors")
    text = text.replace("all 14 selected factors", f"all {len(selected)} selected factors")
    text = text.replace("The 9 remaining nonzero entries", f"The {len(small)} remaining nonzero entries")
    if record["normSign"] == 1:
        text = text.replace("-(residualRow89675NormNat : ℤ)",
                            "(residualRow89675NormNat : ℤ)")
    else:
        assert record["normSign"] == -1
    text = replace_block(text, "private theorem prime_cover", "private theorem smallNine_cover",
                         render_prime_cover(record))
    text = replace_block(text, "private theorem residualRow89675Entries_support",
                         "/-- A genuine localized relation", render_support(entries, selected, small))
    for name in ["residualRow89675OrdinaryPrime_eq", "localizedResidualRow89675",
                 "certifiedRow_83421", "localizedResidualRow89675_at_certifiedIndex"]:
        text = text.replace(f"#print {name}\n", f"#print sig {name}\n")
    forbidden = ["109300", "83436", "residualRow 18 =", "sorry", "admit", "native_decide"]
    assert not any(x in text for x in forbidden), [x for x in forbidden if x in text]
    assert not re.search(r"\bFin 14\b|\bFin 9\b", text)
    for required in ["Fin 149155", "Fin 92618", "Fin 92945", "Fin 92638"]:
        assert required in text
    assert "change KrylovData.residualRow 3 = 89675\n  decide +kernel" in text
    assert text.count("assert_axioms_only") >= 4
    return text


def main() -> None:
    started = time.perf_counter()
    assert __debug__, "run without -O: assertions are exact validation checks"
    frozen.USED_SOURCES.update({HERE, FROZEN_DIR / "generate.py"})
    frozen.verify_norm_definition()
    pilot = json.loads(frozen.source_text(PILOT))
    pilot_records = [x for x in pilot["attempts"] if x.get("sourceRowTested") == SOURCE]
    assert len(pilot_records) == 1
    selected_pilot = pilot_records[0]
    assert selected_pilot["acceptedExactData"]
    assert selected_pilot["selectedResidualK"] == SELECTED_K
    assert selected_pilot["certifiedResidualPosition"] == CERTIFIED_POSITION
    residual = frozen.packed_slots(PROOF / "KrylovData" / "Tables" / "ResidualRow.lean",
                                  "residualRowPage", frozen.RESIDUAL_COUNT, 64, 18,
                                  [RESIDUAL_INDEX])
    assert residual[RESIDUAL_INDEX] == SOURCE
    # Reconstruct the claimed ordinal rather than trusting the briefing or a
    # guessed source prefix: inspect exactly residual slots 0,...,3 and their
    # literal CSR rows.  No unrelated matrix rows are decoded.
    prefix = frozen.packed_slots(PROOF / "KrylovData" / "Tables" / "ResidualRow.lean",
                                 "residualRowPage", frozen.RESIDUAL_COUNT, 64, 18,
                                 list(range(RESIDUAL_INDEX + 1)))
    prefix_sources = [prefix[j] for j in range(RESIDUAL_INDEX + 1)]
    prefix_codes = frozen.packed_slots(FULL / "Payload.lean", "rowCodePage",
                                       frozen.ROWS, 16, 586, prefix_sources)
    prefix_non_scalar = [source for source in prefix_sources if source < 133640]
    assert prefix_non_scalar.index(SOURCE) == 2
    selected_prefix = [source for source in prefix_non_scalar
                       if frozen.decode_raw_row(prefix_codes[source], source)]
    assert len(selected_prefix) == SELECTED_K + 1
    assert selected_prefix.index(SOURCE) == SELECTED_K == 2
    assert selected_prefix[-1] == SOURCE
    codes = frozen.packed_slots(FULL / "Payload.lean", "rowCodePage", frozen.ROWS, 16, 586, [SOURCE])
    code = codes[SOURCE]
    entries = frozen.decode_raw_row(code, SOURCE)
    raws = {x["rawCoordinate"] for x in entries}
    keep_inverse, keep_evidence = targeted_keep_inverse(raws)
    columns = targeted_columns(raws)
    producer = target_relation_input(SOURCE)
    occurrence = [{"family": "residual", "candidateK": CERTIFIED_POSITION,
                   "residualIndex": RESIDUAL_INDEX, "sourceRow": SOURCE,
                   "selectedK": SELECTED_K}]
    record = frozen.build_record(SOURCE, producer, entries, keep_inverse, columns, occurrence)
    record.update({"selectedResidualK": SELECTED_K, "sourceOnlyNonScalarOrdinal": 2,
                   "residualTableIndex": RESIDUAL_INDEX,
                   "certifiedResidualPosition": CERTIFIED_POSITION, "sourceRow": SOURCE})
    record = enrich_record(record, keep_inverse)
    # Independent little-endian base-(131072*32) replay with every word retained.
    count, tail = code % frozen.BASE, code // frozen.BASE
    words = []
    for expected in entries:
        tail, word = divmod(tail, frozen.BASE * frozen.EXP)
        field, column = divmod(word, frozen.BASE)
        coefficient = (-1 if field & 1 else 1) * (field // 2)
        assert (column, field, coefficient) == (expected["rawCoordinate"],
                                                expected["signedField"], expected["signedCoefficient"])
        words.append({"word": word, "field": field, "rawCoordinate": column,
                      "signedCoefficient": coefficient})
    assert count == len(entries) and tail == 0
    hashes = source_hashes()
    evidence_by_raw = {x["rawCoordinate"]: x for x in keep_evidence}
    independent_check(record, evidence_by_raw, hashes)
    # The only enrichment text intentionally differs: Worker A says no Lean theorem
    # has been compiled; this local run must not hard-code compile success either way.
    comparable = json.loads(json.dumps(record))
    comparable["localizedFiniteSupportExactData"]["status"] = selected_pilot["localizedFiniteSupportExactData"]["status"]
    assert comparable == selected_pilot, "rebuilt record differs from lead-replayed pilot record"
    lean = render_proof(record)
    TARGET.write_text(lean, encoding="utf-8", newline="\n")
    certificate = {
        "schema": "elkies28.localized-residual-row-89675.independent-replay.v1",
        "selectedResidualK": SELECTED_K, "residualTableIndex": RESIDUAL_INDEX,
        "certifiedResidualPosition": CERTIFIED_POSITION, "sourceRow": SOURCE,
        "literalResidualSlot": 3,
        "packedResidualReplay": {"slot": RESIDUAL_INDEX, "decodedSource": residual[RESIDUAL_INDEX],
                                 "prefixSources": prefix_sources,
                                 "nonScalarPrefixSources": prefix_non_scalar,
                                 "nonemptySelectedPrefixSources": selected_prefix,
                                 "reconstructedSourceOnlyOrdinal": prefix_non_scalar.index(SOURCE),
                                 "reconstructedSelectedK": selected_prefix.index(SOURCE)},
        "packedCSRReplay": {"rowCodeHex": hex(code), "count": count,
                            "wordBase": frozen.BASE * frozen.EXP, "words": words},
        "selectedRecord": record,
        "targetedKeepEvidence": keep_evidence,
        "inputSha256": source_hashes(),
        "scope": "one finite row only; no generation, family, rank, ordinaryPi surjectivity, hrows, GRH, or global injectivity claim"}
    (OUT / "input-certificate.json").write_text(
        json.dumps(certificate, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    result = {
        "status": "exact replay and source generation passed; Lean compilation pending",
        "sourceRow": SOURCE, "residualSlot": RESIDUAL_INDEX,
        "certifiedPosition": CERTIFIED_POSITION, "a": record["a"], "b": record["b"],
        "algebraicNorm": record["algebraicNorm"], "normSign": record["normSign"],
        "rawEntries": len(entries), "selected": len(record["selectedDatumCoordinates"]),
        "smallNine": len(record["rawCSR"]["entries"]) - len(record["selectedDatumCoordinates"]),
        "deletedNonzero": len(record["deletedRawCoordinates"]),
        "unaccounted": len(record["unaccountedNonzeroDecodedEntries"]),
        "selectedRetainedCoordinates": [x["retainedCoordinate"] for x in record["selectedDatumCoordinates"]],
        "rebuiltRecordExactlyMatchesLeadPilot": True,
        "independentIntegerArtifactCheck": "pass",
        "proofSource": relative(TARGET), "proofSourceSha256": hashlib.sha256(lean.encode()).hexdigest(),
        "elapsedSeconds": time.perf_counter() - started,
        "noLeanLaunchedByGenerator": True}
    (OUT / "verification.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
