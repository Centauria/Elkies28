import K28CertifiedRowKernel
import K28LocalizedRowBound
import K28LocalizedWeakEndpoint
import K28OrdinaryRankGeneration
import K28ScalarAllIntervals
import K28Audit.AxiomCheck

/-!
# Direct use of localized relations on the certified rows

The certified pivot/residual submatrix has the same kernel as the complete
binary matrix. Consequently its rows may be proved directly in the genuine
small-localized square-class group; ordinary integral relations are not needed.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000

open NumberField IsDedekindDomain

namespace Elkies28.K28CertifiedLocalizedRowEndpoint

open Elkies28.FinalProof
open Elkies28.K28CertifiedRowKernel
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28OrdinarySemanticCompat
open Elkies28.K28LocalizedMod2Characters

noncomputable section

/-- The actual required row equations on the certified family. These are
mathematical identities for every genuine localized square-class character. -/
def certifiedLocalizedRowRelations : Prop :=
  ∀ (χ : Character) (k : Fin (p + d)),
    K28TwoLocal.Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0

/-- Extend equations on the certified rows to every original row, using the
proved equality of the selected and full binary kernels. -/
theorem localizedRowRelations_of_certifiedLocalizedRows
    (hrows : certifiedLocalizedRowRelations) :
    Elkies28.K28LocalizedRows.localizedRowRelations := by
  intro χ i
  have hall : K28TwoLocal.Amod.mulVec (characterEvaluation χ) = 0 := by
    apply Elkies28.K28CertifiedRowKernel.Amod_mulVec_eq_zero_of_R_mulVec_eq_zero
      (x := characterEvaluation χ)
    funext k
    change K28TwoLocal.Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0
    exact hrows χ k
  exact congrFun hall i

/-- The localized square-class dimension bound using only the selected
localized rows, with the residual evaluation kernel made explicit. -/
theorem finrank_V0_le_fifteen_add_evaluationKernel_of_certifiedLocalizedRows
    (hrows : certifiedLocalizedRowRelations) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  Elkies28.K28LocalizedWeakEndpoint.finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
    (localizedRowRelations_of_certifiedLocalizedRows hrows)

/-- On the certified family, only equations arising from non-scalar source rows
remain after localization. -/
def certifiedNonScalarLocalizedRowRelations : Prop :=
  ∀ (χ : Character) (k : Fin (p + d)), (certifiedRow k).val < 133640 →
    K28TwoLocal.Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0

/-- The established scalar ordinary relations specialize at the actual source
indices of the certified rows. -/
theorem certifiedLocalizedRowRelations_of_nonScalar
    (hrows : certifiedNonScalarLocalizedRowRelations) : certifiedLocalizedRowRelations := by
  intro χ k
  by_cases hs : (certifiedRow k).val < 133640
  · exact hrows χ k hs
  · exact Elkies28.K28LocalizedMod2Characters.Amod_mulVec_characterEvaluation_coordinate_of_row
      χ (certifiedRow k)
      (Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
        (certifiedRow k) (Nat.le_of_not_gt hs))

/-- Genuine ordinary modulo-square generation, together with the selected
localized row relations, proves the original Elkies rank theorem. -/
theorem rank_elkies28_of_certifiedLocalizedRows_and_ordinaryModTwo_surjective
    (hrows : certifiedLocalizedRowRelations)
    (hsurj : Function.Surjective (ordinaryPiModTwo ordinaryPrime)) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28LocalizedWeakEndpoint.rank_elkies28_of_localizedRows_and_zero_evaluationKernel
    (localizedRowRelations_of_certifiedLocalizedRows hrows)
    (Elkies28.K28OrdinaryRankGeneration.characterEvaluation_ker_eq_bot_of_ordinaryModTwo_surjective hsurj)

/-- After the real scalar-tail substitution, the first remaining row arithmetic
input is the certified non-scalar localized family. -/
theorem rank_elkies28_of_nonScalar_and_ordinaryModTwo_surjective
    (hrows : certifiedNonScalarLocalizedRowRelations)
    (hsurj : Function.Surjective (ordinaryPiModTwo ordinaryPrime)) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  rank_elkies28_of_certifiedLocalizedRows_and_ordinaryModTwo_surjective
    (certifiedLocalizedRowRelations_of_nonScalar hrows) hsurj

end
end Elkies28.K28CertifiedLocalizedRowEndpoint

#print sig Elkies28.K28CertifiedLocalizedRowEndpoint.certifiedLocalizedRowRelations
#print sig Elkies28.K28CertifiedLocalizedRowEndpoint.localizedRowRelations_of_certifiedLocalizedRows
#print sig Elkies28.K28CertifiedLocalizedRowEndpoint.finrank_V0_le_fifteen_add_evaluationKernel_of_certifiedLocalizedRows
#print sig Elkies28.K28CertifiedLocalizedRowEndpoint.rank_elkies28_of_certifiedLocalizedRows_and_ordinaryModTwo_surjective
#print sig Elkies28.K28CertifiedLocalizedRowEndpoint.certifiedNonScalarLocalizedRowRelations
#print sig Elkies28.K28CertifiedLocalizedRowEndpoint.certifiedLocalizedRowRelations_of_nonScalar
#print sig Elkies28.K28CertifiedLocalizedRowEndpoint.rank_elkies28_of_nonScalar_and_ordinaryModTwo_surjective

assert_axioms_only Elkies28.K28CertifiedLocalizedRowEndpoint.localizedRowRelations_of_certifiedLocalizedRows
assert_axioms_only Elkies28.K28CertifiedLocalizedRowEndpoint.finrank_V0_le_fifteen_add_evaluationKernel_of_certifiedLocalizedRows
assert_axioms_only Elkies28.K28CertifiedLocalizedRowEndpoint.rank_elkies28_of_certifiedLocalizedRows_and_ordinaryModTwo_surjective
assert_axioms_only Elkies28.K28CertifiedLocalizedRowEndpoint.certifiedLocalizedRowRelations_of_nonScalar
assert_axioms_only Elkies28.K28CertifiedLocalizedRowEndpoint.rank_elkies28_of_nonScalar_and_ordinaryModTwo_surjective
