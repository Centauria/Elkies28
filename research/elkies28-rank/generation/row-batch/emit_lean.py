#!/usr/bin/env python3
"""Render K28LocalizedNextRow.lean from the one accepted exact candidate.

The immutable RowOne file is used only as a semantic proof template.  Every
row-specific literal (a,b, CSR, raw/retained coordinates, datums, primes, norm,
finite support partition, source index, and certified position) is regenerated
from discovery.json.  The renderer rejects unsupported shape/generalization
rather than silently deleting an entry or importing source-row-1 data.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve()
ROOT = HERE.parents[4]
C1_PRIMES = {2, 5, 7, 11, 13, 17, 19}


def replace_block(text: str, start: str, end: str, replacement: str) -> str:
    assert text.count(start) == 1, start
    before, rest = text.split(start, 1)
    assert end in rest, end
    _, after = rest.split(end, 1)
    return before + replacement + end + after


def vector(values) -> str:
    values = list(values)
    lines, current = [], "  !["
    for index, value in enumerate(values):
        token = str(value) + ("," if index + 1 < len(values) else "]")
        if len(current) + len(token) + 1 > 96:
            lines.append(current.rstrip())
            current = "    "
        current += token + (" " if index + 1 < len(values) else "")
    lines.append(current.rstrip())
    return "\n".join(lines)


def prime_cover(factors, selected):
    primes = [x["rationalPrime"] for x in factors]
    selected_primes = [x["rationalPrime"] for x in selected]
    assert set(primes) <= C1_PRIMES | {3} | set(selected_primes)
    disjunction = " ∨\n      ".join(f"p = {p}" for p in primes)
    pow_lines = "\n".join(
        f"      prime_dvd_pow_eq hp (q := {x['rationalPrime']}) "
        f"(n := {x['multiplicity']}) (by norm_num) (by decide)," for x in factors)
    prime_lines = "\n".join(
        f"      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime {p}),"
        for p in primes)
    selected_index = {x["rationalPrime"]: j for j, x in enumerate(selected)}
    conclusions = []
    for p in primes:
        if p in C1_PRIMES:
            conclusions.append("  · exact Or.inl (hc.mpr (by norm_num))")
        elif p == 3:
            conclusions.append("  · exact Or.inr (Or.inl rfl)")
        else:
            j = selected_index[p]
            conclusions.append(
                f"  · exact Or.inr (Or.inr ⟨{j}, by rw [datum_prime]; "
                "norm_num [nextRowRationalPrime]⟩)")
    rfls = " | ".join(["rfl"] * len(primes))
    return f'''private theorem prime_cover (p : ℕ) (hp : p.Prime) (h : p ∣ nextRowNormNat) :
    p ∣ K28Cubic.c1.natAbs ∨ p = 3 ∨ ∃ i, p = (nextRowDatum i).rationalPrime := by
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
    simpa only [nextRowNormNat, hp.dvd_mul,
{pow_lines}
{prime_lines} or_assoc] using h
  rcases hfactor with {rfls}
{chr(10).join(conclusions)}

'''


def support_theorem(entries, selected, small):
    ns = len(selected)
    selected_index = {x["rawCoordinate"]: j for j, x in enumerate(selected)}
    small_index = {x["rawCoordinate"]: j for j, x in enumerate(small)}
    cases = []
    for x in entries:
        raw = x["rawCoordinate"]
        if raw in small_index:
            cases.append(f"  · exact Or.inr ⟨{small_index[raw]}, rfl⟩")
        else:
            j = selected_index[raw]
            cases.append(f"  · refine Or.inl ⟨{j}, ?_⟩\n"
                         f"    rw [keep_eq ({j} : Fin {ns})]; rfl")
    rfls = " | ".join(["rfl"] * len(entries))
    # Retaining the actual keep expressions here is essential for nontrivial
    # raw-to-retained offsets; do not simplify them to raw indices.
    return f'''private theorem nextRowEntries_support : ∀ e ∈ nextRowEntries,
    (∃ j, e.1 = (FullData.keep (nextRowRetained j)).val) ∨
      (∃ j, e.1 = (nextRowBad j).val) := by
  intro e he
  simp only [nextRowEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with {rfls}
{chr(10).join(cases)}

'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "proof" / "K28LocalizedNextRow.lean")
    parser.add_argument("--check", action="store_true",
                        help="compare the rendered bytes with --output; do not write")
    args = parser.parse_args()
    doc = json.loads((HERE.parent / "discovery.json").read_text(encoding="utf-8"))
    row = doc["acceptedCandidate"]
    assert row is not None and not row["obstacles"]
    assert row["candidateAcceptedForSmallPilot"] and row["factorizationComplete"]
    assert row["remainingCofactor"] == 1 and not row["unaccountedNonzeroDecodedEntries"]
    entries = row["rawCSR"]["entries"]
    selected = row["selectedDatumCoordinates"]
    small = [x for x in entries if x["supportClass"] == "small_rational"]
    assert len(entries) == len(selected) + len(small)
    assert all(x["signedCoefficient"] == 1 for x in selected), \
        "this semantic template currently carries selected valuation one"
    assert all(p not in C1_PRIMES and p not in {3, 48463}
               for p in [x["rationalPrime"] for x in selected])
    assert len({x["rationalPrime"] for x in selected}) == len(selected)
    assert row["normSign"] == -1, "template norm statement is negative"
    occurrences = row["naturalCertifiedFamilyOccurrences"]
    assert len(occurrences) == 1 and occurrences[0]["family"] == "pivot", occurrences
    k = occurrences[0]["candidateK"]
    i = row["sourceRowTested"]
    assert k != i
    n, nb = len(selected), len(small)

    template = (ROOT / "proof" / "K28LocalizedRowOne.lean").read_text(encoding="utf-8")
    text = template.replace(
        "import KrylovData.Tables.PivotRow",
        "import KrylovData.Tables.PivotRow\nimport K28CertifiedRowKernel")
    text = replace_block(text, "/-!", "-/", f'''/-!
# Next controlled non-scalar localized row, source row {i}

The actual {len(entries)} nonzero raw entries comprise {nb} small-prime entries
and {n} selected root datums.  Raw and retained coordinates are related only by
literal FullData.keep lookups.  This file was generated from the bounded exact
row-batch discovery record; no source-row-1 arithmetic literal is reused.
''')
    text = text.replace("namespace Elkies28.K28LocalizedRowOne",
                        "namespace Elkies28.K28LocalizedNextRow")
    text = text.replace("end Elkies28.K28LocalizedRowOne",
                        "end Elkies28.K28LocalizedNextRow")
    text = text.replace("open Elkies28.K28LocalizedPrincipalRelations Elkies28.K28TwoLocal",
                        "open Elkies28.K28LocalizedPrincipalRelations Elkies28.K28TwoLocal "
                        "Elkies28.K28CertifiedRowKernel")
    text = text.replace("localizedRowOne", "localizedNextRow")
    text = text.replace("rowOne", "nextRow")
    text = text.replace("a1", "a2").replace("b1", "b2").replace("hab1", "hab2")
    text = text.replace("Fin 13", f"Fin {n}").replace("Fin 10", f"Fin {nb}")
    text = re.sub(r"\bthirteen\b", str(n), text)
    text = re.sub(r"\bten\b", str(nb), text)
    text = text.replace("private def a2 : ℤ := -14792492632496",
                        f"private def a2 : ℤ := {row['a']}")
    text = text.replace("private def b2 : ℤ := 5", f"private def b2 : ℤ := {row['b']}")
    offsets = [(x["rawCoordinate"], x["retainedCoordinate"]) for x in selected
               if x["rawCoordinate"] != x["retainedCoordinate"]]
    offset_text = ", ".join(f"raw {r} → retained {c}" for r, c in offsets)
    text = text.replace(
        "/-- Actual retained coordinates; observe that the last differs from raw 51875. -/",
        f"/-- Actual retained coordinates; nontrivial lookups are {offset_text}. -/")
    text = text.replace("signed-field encoding of source matrix row one",
                        f"signed-field encoding of source matrix row {i}")

    entry_tokens = [f"({x['rawCoordinate']},{x['signedField']})" for x in entries]
    entry_lines = []
    for start in range(0, len(entry_tokens), 10):
        prefix = "  [" if start == 0 else "    "
        suffix = "," if start + 10 < len(entry_tokens) else "]"
        entry_lines.append(prefix + ", ".join(entry_tokens[start:start+10]) + suffix)
    text = replace_block(text, "private def nextRowEntries : List Entry :=",
                         "\n\n/-- Raw coordinates",
                         "private def nextRowEntries : List Entry :=\n" + "\n".join(entry_lines))
    text = replace_block(text, "def nextRowRawCoord", "\n\n/-- Actual retained",
                         f"def nextRowRawCoord : Fin {n} → Fin 92945 :=\n" +
                         vector(x["rawCoordinate"] for x in selected))
    text = replace_block(text, "def nextRowRetained", "\n\n/-- Actual root-labelled",
                         f"def nextRowRetained : Fin {n} → Fin 92638 :=\n" +
                         vector(x["retainedCoordinate"] for x in selected))
    text = replace_block(text, "def nextRowDatum", "\n\n/-- The exact rational primes",
                         f"def nextRowDatum : Fin {n} → Datum :=\n" +
                         vector(x["datum"]["datumName"] for x in selected))
    text = replace_block(text, "private def nextRowRationalPrime", "\n\n/-- Exact total absolute norm",
                         f"private def nextRowRationalPrime : Fin {n} → ℕ :=\n" +
                         vector(x["rationalPrime"] for x in selected))
    factor_lines = []
    factors = row["absoluteNormFactorization"]
    for start in range(0, len(factors), 8):
        chunk = factors[start:start+8]
        prefix = "  " if start == 0 else "    "
        body = " * ".join(f"{x['rationalPrime']}^{x['multiplicity']}" for x in chunk)
        suffix = " *" if start + 8 < len(factors) else ""
        factor_lines.append(prefix + body + suffix)
    text = replace_block(text, "private def nextRowNormNat : ℕ :=",
                         "\n\nprivate def rowIntegral",
                         "private def nextRowNormNat : ℕ :=\n" + "\n".join(factor_lines))
    text = text.replace(
        "/-- Exact total absolute norm, including the new small factor 3 and 19^3. -/",
        "/-- Exact complete absolute norm, including every prime multiplicity. -/")
    text = replace_block(text, "private theorem prime_cover", "private theorem smallNine_cover",
                         prime_cover(factors, selected))
    text = replace_block(text, "private def nextRowBad :", "private theorem nextRowBad_certified",
                         f"private def nextRowBad : Fin {nb} → Fin 92945 :=\n" +
                         vector(x["rawCoordinate"] for x in small) + "\n" +
                         f"private def nextRowBadPrime : Fin {nb} → ℕ :=\n" +
                         vector(x["rationalPrime"] for x in small) + "\n\n")
    text = text.replace("decode 131072 32 (FullData.rowCode 1)",
                        f"decode 131072 32 (FullData.rowCode {i})")
    text = replace_block(text, "private theorem nextRowEntries_support",
                         "/-- The localized row relation",
                         support_theorem(entries, selected, small))
    tail = f'''/-- The localized row relation is for actual source matrix row {i}. -/
theorem localizedNextRow (χ : Character) :
    Amod.mulVec (characterEvaluation χ) ({i} : Fin 149155) = 0 := by
  exact Elkies28.K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support
    a2 b2 hab2 nextRowNormNat absNorm_scaled nextRowDatum nextRowRetained
    nextRowOrdinaryPrime_eq ordinary_injective datum_mem cert_hb smallNine_cover
    ({i} : Fin 149155) nextRowEntries nextRow_decode selected_coeff
    nextRowBad nextRowBadPrime nextRowBad_certified nextRowEntries_bound nextRowEntries_support χ

/-- Independent literal lookup through the actual pivot certifiedRow branch. -/
theorem certifiedRow_{k} : certifiedRow ({k} : Fin 92618) = ({i} : Fin 149155) := by
  apply Fin.ext
  change KrylovData.pivotRow {k} = {i}
  decide +kernel

/-- The same true source-row equation at its independent certified position. -/
theorem localizedNextRow_at_certifiedIndex (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow ({k} : Fin 92618)) = 0 := by
  rw [certifiedRow_{k}]
  exact localizedNextRow χ

assert_axioms_only nextRowOrdinaryPrime_eq
assert_axioms_only localizedNextRow
assert_axioms_only certifiedRow_{k}
assert_axioms_only localizedNextRow_at_certifiedIndex

#print nextRowOrdinaryPrime_eq
#print localizedNextRow
#print certifiedRow_{k}
#print localizedNextRow_at_certifiedIndex

'''
    text = replace_block(text, "/-- The localized row relation", "end\nend Elkies28.K28LocalizedNextRow", tail)
    assert "-14792492632496" not in text
    assert "51875" not in text and "57766" not in text
    assert re.search(r"\b(sorry|admit|native_decide)\b", text) is None
    if args.check:
        assert args.output.read_text(encoding="utf-8") == text
    else:
        args.output.write_text(text, encoding="utf-8", newline="\n")
    print(json.dumps({"output": str(args.output), "checkOnly": args.check, "sourceRow": i,
                      "certifiedPivotPosition": k, "rawEntries": len(entries),
                      "selected": n, "small": nb, "primalityCoverFactors": len(factors),
                      "lineCount": len(text.splitlines())}, indent=2))


if __name__ == "__main__":
    main()
