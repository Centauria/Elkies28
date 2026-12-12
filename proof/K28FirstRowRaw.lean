import K28SparseMain
import K28LocalizedPrincipalRelations
import K28NormParityPrime
import K28LinearFactorNorm
import K28SmallBadLocalization

/-!
# Literal raw data for the first non-scalar relation

The nine small raw evaluations vanish by actual prime membership and transport.
No claim is made that the twenty-one raw coordinates have injective prime images.
-/

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors
open Elkies28.PackedCSR

namespace Elkies28.K28FirstRowRaw

noncomputable section
open scoped Classical
open Elkies28.K28OrdinaryPresentation Elkies28.K28RetainedColumns
open Elkies28.K28LocalizedMod2Characters Elkies28.K28LocalizedTwoRowRelations
open Elkies28.K28LocalizedPrincipalRelations Elkies28.K28TwoLocal
open Elkies28.K28SmallLocalization Elkies28.FactorRingTransport
open Elkies28.K28PrimeThree Elkies28.K28ValuationAtoms Elkies28.K28NormParity
open Elkies28.K28RootDatum Elkies28.K28LinearFactorNorm

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

private theorem under_eq_span_below (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    v.asIdeal.under ℤ = Ideal.span {(below v : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

private theorem small_of_prime (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (hv : below v = p)
    (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 48463) :
    factorHeightOneSpectrumEquiv_K28.symm v ∈ Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  rw [← smallBadPlaces_eq_smallPlaces]
  letI : Fact p.Prime := ⟨hp⟩
  have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    rw [← hv]
    exact (under_eq_span_below v).symm
  apply transported_mem_smallBadPlaces p hp v hover
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [smallRationalPrimes, natGenerator_rationalPlace]

private def smallRaw : Fin 9 → Fin 92945 := ![0, 1, 5, 6, 8, 9, 10, 12, 13]
private def smallRational : Fin 9 → ℕ := ![2, 2, 5, 5, 7, 11, 13, 17, 19]

private theorem small_raw_below (i : Fin 9) : below (rawPrime (smallRaw i)) = smallRational i := by
  rw [show below (rawPrime (smallRaw i)) =
      (rawData.get (Fin.cast rawData_length.symm (smallRaw i))).rationalPrime by
    change ((rawData.get (Fin.cast rawData_length.symm (smallRaw i))).prime.asIdeal.under ℤ).absNorm = _
    rw [← (rawData.get (Fin.cast rawData_length.symm (smallRaw i))).mem_primesOver.2.over,
      Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]]
  fin_cases i <;> rfl

/-- The remaining twelve literal raw columns of row zero. -/
def rawCoord : Fin 12 → Fin 92945 :=
  ![121, 331, 928, 933, 1090, 1917, 2779, 10643, 22557, 24269, 32632, 46754]

/-- Evaluation on a genuine raw-coordinate ordinary prime after localization. -/
def rawEval (χ : Character) (c : Fin 92945) : ZMod 2 :=
  primeCharacter χ (rawPrime c)

private theorem small_raw_eval (χ : Character) (i : Fin 9) : rawEval χ (smallRaw i) = 0 := by
  apply primeCharacter_eq_zero_of_smallPlace χ (rawPrime (smallRaw i))
  apply small_of_prime (smallRational i) (by fin_cases i <;> norm_num [smallRational])
    _ (small_raw_below i)
  fin_cases i <;> simp [smallRational, smallRaw]

private theorem first_raw_decode : decode 131072 32 (FullData.rowCode 0) =
    [(0,2), (1,21), (5,2), (6,7), (8,5), (9,3), (10,5), (12,5), (13,3),
      (121,2), (331,2), (928,2), (933,2), (1090,2), (1917,2), (2779,2),
      (10643,2), (22557,2), (24269,2), (32632,2), (46754,2)] := by
  decide +kernel

/-- The complete literal signed raw row reduces to twelve evaluations after
real small-place cancellation. -/
theorem first_raw_sum (χ : Character) :
    ∑ c, lookup (decode 131072 32 (FullData.rowCode 0)) c.val • rawEval χ c =
      ∑ i : Fin 12, rawEval χ (rawCoord i) := by
  rw [first_raw_decode]
  let es : List Entry := [(0,2), (1,21), (5,2), (6,7), (8,5), (9,3), (10,5),
    (12,5), (13,3), (121,2), (331,2), (928,2), (933,2), (1090,2), (1917,2),
    (2779,2), (10643,2), (22557,2), (24269,2), (32632,2), (46754,2)]
  have hu : UniqueCols es := by decide
  have hb : ∀ e ∈ es, e.1 < 92945 := by decide
  change (∑ c, lookup es c.val • rawEval χ c = _)
  rw [SparseCSR.sum_lookup (rawEval χ) es hu hb]
  have hs0 : rawEval χ (0 : Fin 92945) = 0 := small_raw_eval χ 0
  have hs1 : rawEval χ (1 : Fin 92945) = 0 := small_raw_eval χ 1
  have hs2 : rawEval χ (5 : Fin 92945) = 0 := small_raw_eval χ 2
  have hs3 : rawEval χ (6 : Fin 92945) = 0 := small_raw_eval χ 3
  have hs4 : rawEval χ (8 : Fin 92945) = 0 := small_raw_eval χ 4
  have hs5 : rawEval χ (9 : Fin 92945) = 0 := small_raw_eval χ 5
  have hs6 : rawEval χ (10 : Fin 92945) = 0 := small_raw_eval χ 6
  have hs7 : rawEval χ (12 : Fin 92945) = 0 := small_raw_eval χ 7
  have hs8 : rawEval χ (13 : Fin 92945) = 0 := small_raw_eval χ 8
  simp [es, SparseCSR.entryTerm, signed, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
    Fin.sum_univ_succ, rawCoord]

assert_axioms_only first_raw_sum

end
end Elkies28.K28FirstRowRaw
