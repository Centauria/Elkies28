import K28CertifiedRowKernel
import K28ScalarAllIntervals
import K28OrdinaryRankGeneration
import K28Audit.AxiomCheck

/-!
# Scalar-tail arithmetic on the actual certified row family

The scalar theorem is indexed by the original row, not by a position in a
selected family.  This module uses that distinction explicitly.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000

open NumberField IsDedekindDomain

namespace Elkies28.K28CertifiedRowTail

open Elkies28.FinalProof
open Elkies28.K28CertifiedRowKernel
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28OrdinarySemanticCompat
open Elkies28.K28LocalizedMod2Characters

noncomputable section

/-- Ordinary principal relations still needed on genuinely non-scalar certified
source rows. No assumption about prefix or selected-family layout is made. -/
def certifiedNonScalarRowRelations : Prop :=
  ∀ k, (certifiedRow k).val < 133640 →
    ordinaryPi (FullData.A.row (certifiedRow k)) = 0

/-- The existing scalar-tail proof applies according to the actual source-row
value, yielding all relations on the certified pivot/residual family. -/
theorem certifiedRowRelations_of_nonScalar
    (hnonScalar : certifiedNonScalarRowRelations) : certifiedRowRelations := by
  intro k
  by_cases hk : 133640 ≤ (certifiedRow k).val
  · exact Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows
      (certifiedRow k) hk
  · exact hnonScalar k (Nat.lt_of_not_ge hk)

/-- The surviving ordinary square-generation input eliminates the evaluation
kernel and bounds the genuine small-localized class quotient. -/
theorem finrank_V0_le_fifteen_of_nonScalar_and_ordinaryModTwo_surjective
    (hnonScalar : certifiedNonScalarRowRelations)
    (hsurj : Function.Surjective (ordinaryPiModTwo ordinaryPrime)) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤ 15 := by
  have hker := Elkies28.K28OrdinaryRankGeneration.characterEvaluation_ker_eq_bot_of_ordinaryModTwo_surjective hsurj
  have hbound := finrank_V0_le_fifteen_add_evaluationKernel_of_certifiedRows
    (certifiedRowRelations_of_nonScalar hnonScalar)
  have hzero : Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) = 0 := by
    rw [hker]
    exact finrank_bot _ _
  simpa only [hzero, Nat.add_zero] using hbound

/-- Exact original-rank consumer with only the genuinely remaining non-scalar
row relations and ordinary modulo-square generation as its arithmetic inputs. -/
theorem rank_elkies28_of_nonScalar_and_ordinaryModTwo_surjective
    (hnonScalar : certifiedNonScalarRowRelations)
    (hsurj : Function.Surjective (ordinaryPiModTwo ordinaryPrime)) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28LocalizedWeakEndpoint.rank_elkies28_of_localizedRows_and_zero_evaluationKernel
    (localizedRowRelations_of_certifiedRows
      (certifiedRowRelations_of_nonScalar hnonScalar))
    (Elkies28.K28OrdinaryRankGeneration.characterEvaluation_ker_eq_bot_of_ordinaryModTwo_surjective hsurj)

end
end Elkies28.K28CertifiedRowTail

#print sig Elkies28.K28CertifiedRowTail.certifiedNonScalarRowRelations
#print sig Elkies28.K28CertifiedRowTail.certifiedRowRelations_of_nonScalar
#print sig Elkies28.K28CertifiedRowTail.finrank_V0_le_fifteen_of_nonScalar_and_ordinaryModTwo_surjective
#print sig Elkies28.K28CertifiedRowTail.rank_elkies28_of_nonScalar_and_ordinaryModTwo_surjective

assert_axioms_only Elkies28.K28CertifiedRowTail.certifiedRowRelations_of_nonScalar
assert_axioms_only Elkies28.K28CertifiedRowTail.finrank_V0_le_fifteen_of_nonScalar_and_ordinaryModTwo_surjective
assert_axioms_only Elkies28.K28CertifiedRowTail.rank_elkies28_of_nonScalar_and_ordinaryModTwo_surjective
