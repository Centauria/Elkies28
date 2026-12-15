import K28OrdinarySemanticCompat
import K28LocalizedFiveEndpoint
import K28Audit.AxiomCheck

/-!
# Transport from ordinary generation modulo squares to localized characters

This is a genuine class-group square-class transport theorem. It does not
claim the missing ordinary generation from a dimension lower bound alone.
The original curve endpoint below retains the complete ordinary row relations
and the genuine ordinary square-generation input explicitly.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option Elab.async false

open NumberField IsDedekindDomain
open Elkies28 Elkies28.FactorRingTransport Elkies28.LargeRamifiedFactorCover
open Elkies28.K28OrdinaryPresentation Elkies28.K28OrdinarySemanticCompat
open Elkies28.K28LocalizedMod2Characters

namespace Elkies28.K28OrdinaryRankGeneration

noncomputable section

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- Ordinary square-generation implies that a localized character vanishing on
all retained ideals is itself zero.

The proof deliberately avoids constructing an induced map between quotient
types. Given an ordinary class `z`, generation supplies mod-two coefficients.
Their integral lifts give an integral vector `y`. The difference between `z`
and `ordinaryPi y` is divisible by two in the ordinary class group; applying
the actual ordinary-to-localized map then proves the required equality in the
localized square-class group. -/
theorem characterEvaluation_ker_eq_bot_of_ordinaryModTwo_surjective
    (hsurj : Function.Surjective
      (Elkies28.K28OrdinarySemanticCompat.ordinaryPiModTwo ordinaryPrime)) :
    LinearMap.ker characterEvaluation = ⊥ := by
  ext χ
  change characterEvaluation χ = 0 ↔ χ = 0
  constructor
  · intro hχ
    have hχj (j : Fin 92638) : χ (localizedModTwo j) = 0 := by
      have hj := congrFun hχ j
      change χ (localizedModTwo j) = 0 at hj
      exact hj
    ext x
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective
      (TwoRankQuotient.twoMap
        (Additive (ClassGroup (smallPlaces.integer FactorField)))).range x
    obtain ⟨z, rfl⟩ := ordinaryToSmall_surjective w
    obtain ⟨c, hc⟩ := hsurj
      (Elkies28.ClassRankMatrix.modTwoQuot OrdinaryClassGroup z)
    let y : Fin 92638 → ℤ := fun j => ((c j).val : ℤ)
    have hy : rawRowModTwo y = c := by
      funext j
      exact ZMod.intCast_zmod_cast (c j)
    have hq : Elkies28.ClassRankMatrix.modTwoQuot OrdinaryClassGroup z =
        Elkies28.ClassRankMatrix.modTwoQuot OrdinaryClassGroup
          (Elkies28.K28OrdinarySemanticCompat.ordinaryPi ordinaryPrime y) := by
      rw [← Elkies28.K28OrdinarySemanticCompat.ordinaryPiModTwo_rawRow]
      rw [hy]
      exact hc.symm
    have hdiff : z - Elkies28.K28OrdinarySemanticCompat.ordinaryPi ordinaryPrime y ∈
        (TwoRankQuotient.twoMap OrdinaryClassGroup).range := by
      have hq0 : Elkies28.ClassRankMatrix.modTwoQuot OrdinaryClassGroup
          (z - Elkies28.K28OrdinarySemanticCompat.ordinaryPi ordinaryPrime y) = 0 := by
        rw [map_sub, hq, sub_self]
      rw [Elkies28.ClassRankMatrix.modTwoQuot, ← AddMonoidHom.mem_ker,
        QuotientAddGroup.ker_mk'] at hq0
      exact hq0
    obtain ⟨d, hd⟩ := hdiff
    change (2 : ℕ) • d =
      z - Elkies28.K28OrdinarySemanticCompat.ordinaryPi ordinaryPrime y at hd
    have hmem : ordinaryToSmall z - ordinaryToSmall
        (Elkies28.K28OrdinarySemanticCompat.ordinaryPi ordinaryPrime y) ∈
        (TwoRankQuotient.twoMap
          (Additive (ClassGroup (smallPlaces.integer FactorField)))).range := by
      refine ⟨ordinaryToSmall d, ?_⟩
      change (2 : ℕ) • ordinaryToSmall d = ordinaryToSmall z -
        ordinaryToSmall
          (Elkies28.K28OrdinarySemanticCompat.ordinaryPi ordinaryPrime y)
      rw [← map_nsmul, hd, map_sub]
    have hq0 : Elkies28.ClassRankMatrix.modTwoQuot
        (Additive (ClassGroup (smallPlaces.integer FactorField)))
        (ordinaryToSmall z - ordinaryToSmall
          (Elkies28.K28OrdinarySemanticCompat.ordinaryPi ordinaryPrime y)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hmem
    have hqsmall : Elkies28.ClassRankMatrix.modTwoQuot
        (Additive (ClassGroup (smallPlaces.integer FactorField))) (ordinaryToSmall z) =
        Elkies28.ClassRankMatrix.modTwoQuot
          (Additive (ClassGroup (smallPlaces.integer FactorField)))
          (ordinaryToSmall
            (Elkies28.K28OrdinarySemanticCompat.ordinaryPi ordinaryPrime y)) := by
      apply eq_of_sub_eq_zero
      rw [← map_sub]
      exact hq0
    calc
      χ (Elkies28.ClassRankMatrix.modTwoQuot
          (Additive (ClassGroup (smallPlaces.integer FactorField))) (ordinaryToSmall z)) =
          χ (Elkies28.ClassRankMatrix.modTwoQuot
            (Additive (ClassGroup (smallPlaces.integer FactorField)))
            (ordinaryToSmall
              (Elkies28.K28OrdinarySemanticCompat.ordinaryPi ordinaryPrime y))) :=
        congrArg χ hqsmall
      _ = 0 := by
        rw [Elkies28.K28OrdinarySemanticCompat.ordinaryPi_apply]
        simp only [map_sum, map_zsmul]
        have hz (j : Fin 92638) : χ (Elkies28.ClassRankMatrix.modTwoQuot
            (Additive (ClassGroup (smallPlaces.integer FactorField)))
            (ordinaryToSmall
              (Elkies28.K28OrdinarySemanticCompat.ordinaryClass ordinaryPrime j))) = 0 := by
          simpa only [localizedModTwo,
            Elkies28.K28OrdinarySemanticCompat.produced_ordinaryClass_eq_rankBridgeClass]
            using hχj j
        simp only [hz, smul_zero, Finset.sum_const_zero]
  · intro hχ
    rw [hχ, map_zero]

/-- The original curve, conditional only on the supplied full ordinary rows and
real ordinary square-generation; no false implication from a lower two-rank is
inserted here. -/
theorem rank_elkies28_of_rows_and_ordinaryModTwo_surjective
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0)
    (hgen : Function.Surjective
      (Elkies28.K28OrdinarySemanticCompat.ordinaryPiModTwo ordinaryPrime)) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28LocalizedFiveEndpoint.rank_elkies28_of_rows_and_zero_evaluationKernel hrows
    (characterEvaluation_ker_eq_bot_of_ordinaryModTwo_surjective hgen)

end
end Elkies28.K28OrdinaryRankGeneration

#print sig Elkies28.K28OrdinaryRankGeneration.characterEvaluation_ker_eq_bot_of_ordinaryModTwo_surjective
#print sig Elkies28.K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective
assert_axioms_only Elkies28.K28OrdinaryRankGeneration.characterEvaluation_ker_eq_bot_of_ordinaryModTwo_surjective
assert_axioms_only Elkies28.K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective
