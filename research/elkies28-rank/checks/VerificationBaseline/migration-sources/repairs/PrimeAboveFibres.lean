/- Ideal-level form of the fibre decomposition of literal primesAbove sets. -/
import UnitRankTransport

open IsDedekindDomain

namespace Elkies28.UnitSquares

noncomputable section

variable {R B : Type*} [CommRing R] [IsDedekindDomain R]
  [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]

/-- The `under`-fibre over `v` is exactly the set of prime ideals lying over
`v.asIdeal`. -/
noncomputable def underFiberEquivPrimesOver [FaithfulSMul R B]
    (v : HeightOneSpectrum R) :
    {w : HeightOneSpectrum B // w.under R = v} ≃ v.asIdeal.primesOver B :=
  Set.BijOn.equiv (s := {w : HeightOneSpectrum B | w.under R = v})
    (t := ↑(v.asIdeal.primesOver B)) HeightOneSpectrum.asIdeal
    ⟨fun w hw => ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩⟩,
      fun _ _ _ _ h => HeightOneSpectrum.ext h,
      fun Q hQ => by
        let w : HeightOneSpectrum B :=
          ⟨Q, hQ.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hQ⟩
        have hw : w.under R = v := HeightOneSpectrum.ext hQ.2.over.symm
        exact ⟨w, hw, rfl⟩⟩

lemma card_underFiber_eq_card_primesOver [FaithfulSMul R B]
    (v : HeightOneSpectrum R) :
    Nat.card {w : HeightOneSpectrum B // w.under R = v} =
      Nat.card (v.asIdeal.primesOver B) :=
  Nat.card_congr (underFiberEquivPrimesOver v)

/-- The literal primesAbove cardinality, as a sum of ideal-level primesOver
cardinalities.  This is the direct input format for ideal factorization
certificates; no such certificates or numerical total are supplied here. -/
theorem ncard_primesAbove_eq_sum_primesOver [Module.IsTorsionFree R B]
    [FaithfulSMul R B] (S : Set (HeightOneSpectrum R)) (hS : S.Finite) :
    letI : Fintype S := hS.fintype
    (HeightOneSpectrum.primesAbove R B S).ncard =
      ∑ v : S, Nat.card (v.1.asIdeal.primesOver B) := by
  letI : Fintype S := hS.fintype
  rw [ncard_primesAbove_eq_sum_fibres S hS]
  apply Finset.sum_congr rfl
  intro v hv
  exact card_underFiber_eq_card_primesOver v.1

#print axioms Elkies28.UnitSquares.underFiberEquivPrimesOver
#print axioms Elkies28.UnitSquares.card_underFiber_eq_card_primesOver
#print axioms Elkies28.UnitSquares.ncard_primesAbove_eq_sum_primesOver

end

end Elkies28.UnitSquares

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

/-- Final unit-space adapter in ideal-factorization format.  The sum remains a
hypothesis: 12 base primes do not by themselves imply a total of 26. -/
theorem dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_primesOver_sum
    (e : ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor ≃+*
      𝓞 K28Cubic.K)
    (hsum : letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ),
        Nat.card (v.1.asIdeal.primesOver
          (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)) = 26) :
    dimE28UnitSquare = 29 := by
  let B := ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor
  let S := ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)
  letI : Module.IsTorsionFree (𝓞 ℚ) B :=
    ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ) e28Factor
  apply dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_ncard e
  rw [Elkies28.UnitSquares.ncard_primesAbove_eq_sum_primesOver S
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))]
  exact hsum

#print axioms Elkies28.E28Norm.dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_primesOver_sum

end

end Elkies28.E28Norm
