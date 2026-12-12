import K28FirstRowRaw
import K28LocalizedObstruction
import K28Audit.AxiomCheck

/-!
# Reusable bridges for the first non-scalar localized row

The raw sparse-row and small-prime cancellation are supplied by the separately
verified `K28FirstRowRaw`.  This file only transports their actual evaluations
through the defined zero-extended retained row.  It makes no claim about
outside-factor valuations or injectivity of raw-coordinate primes.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedFirstNonScalarRowSupport

noncomputable section
open scoped Classical
open Elkies28.K28OrdinaryPresentation Elkies28.K28RetainedColumns
open Elkies28.K28LocalizedMod2Characters Elkies28.K28TwoLocal
open Elkies28.K28LocalizedPrincipalRelations
open Elkies28.K28PrimeThree Elkies28.K28ValuationAtoms
open Elkies28.K28SmallLocalization Elkies28.FactorRingTransport
open Elkies28.K28NormParity
open Elkies28.K28FirstRowRaw

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The zero-extension map commutes with evaluation of a localized character.
This is the actual quotient map on the raw and ordinary class groups. -/
theorem sum_zeroExtend_eval (χ : Character) (x : Fin 92638 → ℤ) :
    ∑ c, zeroExtend x c • rawEval χ c = ∑ j, x j • characterEvaluation χ j := by
  let φ : Additive (ClassGroup (𝓞 K28Cubic.K)) →+ ZMod 2 :=
    Elkies28.K28LocalizedObstruction.ordinaryPullbackFunctional χ
  have h := congrArg φ (Elkies28.K28RawAssembly.raw_sum_zeroExtend x)
  simpa only [φ, map_sum, map_zsmul, rawEval, rawClass, ordinaryClass,
    characterEvaluation_apply, localizedModTwo, primeCharacter,
    Elkies28.K28LocalizedObstruction.ordinaryPullbackFunctional_apply,
    Int.cast_smul_eq_zsmul (ZMod 2)] using h

/-- The complete signed raw row, including its nine genuinely small columns,
has the same localized evaluation as the retained row. -/
theorem first_row_character_sum_eq_selected (χ : Character) :
    ∑ j, FullData.A.row (0 : Fin 149155) j • characterEvaluation χ j =
      ∑ i : Fin 12, rawEval χ (rawCoord i) := by
  calc
    _ = ∑ c, zeroExtend (FullData.A.row (0 : Fin 149155)) c • rawEval χ c :=
      (sum_zeroExtend_eval χ (FullData.A.row (0 : Fin 149155))).symm
    _ = ∑ c, (Elkies28.PackedCSR.raw 131072 32 FullData.rowCode).row
        (0 : Fin 149155) c • rawEval χ c := by
      rw [Elkies28.K28RetainedColumns.rawRow_eq_zero_extend (0 : Fin 149155)]
    _ = ∑ i : Fin 12, rawEval χ (rawCoord i) := first_raw_sum χ

/-- The twelve actual retained coordinates, in datum-table order. -/
def firstRowRetained : Fin 12 → Fin 92638 :=
  ![121, 331, 928, 933, 1090, 1917, 2779, 10643, 22557, 24269, 32632, 46750]

/-- Exact root-labelled datums for those coordinates. -/
def firstRowDatum : Fin 12 → Elkies28.K28RootDatum.Datum := ![
  Elkies28.K28R000.datum106, Elkies28.K28R001.datum116,
  Elkies28.K28R004.datum113, Elkies28.K28R004.datum118,
  Elkies28.K28R005.datum075, Elkies28.K28R009.datum102,
  Elkies28.K28R013.datum164, Elkies28.K28R053.datum026,
  Elkies28.K28Q012.datum340, Elkies28.K28Q017.datum052,
  Elkies28.K28Q038.datum015, Elkies28.K28Q073.datum137]

/-- The rational primes are literally read from the twelve root datums. -/
def firstRowRationalPrime : Fin 12 → ℕ :=
  ![619, 2203, 7193, 7283, 8747, 16607, 25153, 112663, 256181, 277883, 385141, 570233]

theorem firstRowDatum_rawColumn (i : Fin 12) :
    (firstRowDatum i).rawColumn = (rawCoord i).val := by
  fin_cases i <;> rfl

theorem firstRowDatum_rationalPrime (i : Fin 12) :
    (firstRowDatum i).rationalPrime = firstRowRationalPrime i := by
  fin_cases i <;> rfl

/-- Actual original rawData lookup, not an equality guessed from labels. -/
theorem firstRowRawPrime_eq (i : Fin 12) :
    rawPrime (rawCoord i) = (firstRowDatum i).primeIdeal := by
  fin_cases i <;> rfl

theorem firstRowKeep_eq (i : Fin 12) :
    FullData.keep (firstRowRetained i) = rawCoord i := by
  fin_cases i <;> decide +kernel

/-- The retained ordinary primes are the primes attached to the actual datums. -/
theorem firstRowOrdinaryPrime_eq (i : Fin 12) :
    ordinaryPrime (firstRowRetained i) = (firstRowDatum i).primeIdeal := by
  rw [ordinaryPrime, firstRowKeep_eq]
  exact firstRowRawPrime_eq i

private theorem firstRowRationalPrime_inj {i j : Fin 12}
    (h : (firstRowDatum i).primeIdeal = (firstRowDatum j).primeIdeal) :
    (firstRowDatum i).rationalPrime = (firstRowDatum j).rationalPrime := by
  have hu : Ideal.span {((firstRowDatum i).rationalPrime : ℤ)} =
      Ideal.span {((firstRowDatum j).rationalPrime : ℤ)} := by
    calc
      _ = (firstRowDatum i).primeIdeal.asIdeal.under ℤ :=
        (firstRowDatum i).primeIdeal_mem.2.over
      _ = (firstRowDatum j).primeIdeal.asIdeal.under ℤ := by rw [h]
      _ = _ := (firstRowDatum j).primeIdeal_mem.2.over.symm
  have habs := congrArg Ideal.absNorm hu
  simpa only [Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] using habs

/-- Injectivity is proved only for this selected twelve-fold family. -/
theorem firstRowOrdinary_injective :
    Function.Injective (fun i => ordinaryPrime (firstRowRetained i)) := by
  intro i j h
  have hp : (firstRowDatum i).rationalPrime = (firstRowDatum j).rationalPrime := by
    apply firstRowRationalPrime_inj
    rw [← firstRowOrdinaryPrime_eq i, ← firstRowOrdinaryPrime_eq j]
    exact h
  rw [firstRowDatum_rationalPrime i, firstRowDatum_rationalPrime j] at hp
  fin_cases i <;> fin_cases j <;> norm_num [firstRowRationalPrime] at hp <;> rfl

assert_axioms_only sum_zeroExtend_eval
assert_axioms_only first_row_character_sum_eq_selected
assert_axioms_only firstRowDatum_rawColumn
assert_axioms_only firstRowDatum_rationalPrime
assert_axioms_only firstRowRawPrime_eq
assert_axioms_only firstRowKeep_eq
assert_axioms_only firstRowOrdinaryPrime_eq
assert_axioms_only firstRowOrdinary_injective

end
end Elkies28.K28LocalizedFirstNonScalarRowSupport
