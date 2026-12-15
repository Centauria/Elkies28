import K28SmallFiveCertificate
import K28LocalizedMod2Bound
import K28LocalizedDefectEndpoint
import K28Audit.AxiomCheck

/-!
# The five genuine small restrictions in the original-curve endpoint

The numerical minor and the real prime/localization semantics are checked
independently before they enter the bound. No ordinary integral surjectivity,
full class-number formula, Smith normal form or generation assumption is used.
The complete row relations and the actual evaluation kernel remain explicit.
-/

open Polynomial NumberField IsDedekindDomain
open Elkies28 Elkies28.FactorRingTransport Elkies28.K28OrdinaryPresentation
open Elkies28.K28SmallFiveCertificate Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedMod2Bound

namespace Elkies28.K28LocalizedFiveEndpoint
noncomputable section

/-- Instantiate the small-prime certificate at the actual five retained primes. -/
theorem five_nsCertificate : NSmallRestrictionCertificate fiveRestriction := by
  change NSmallRestrictionCertificate (smallPrimeColumnRestriction coord)
  exact smallPrimeColumnRestriction_nsCertificate coord
    (small_prime_certificate_of_actual_small_places coord allFive_mem_smallPlaces)

/-- The exact small-localized bound from the five genuine coordinates. -/
theorem finrank_V0_le_fifteen_add_evaluationKernel_of_rows
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  finrank_V0_le_fifteen_add_finrank_ker_characterEvaluation
    fiveRestriction five_nsCertificate five_le_rank_fiveRestriction hrows

/-- On the original curve, complete real row relations give rank at most
28 plus the actual localized evaluation defect. -/
theorem rank_elkies28_le_twenty_eight_add_evaluationKernel_of_rows
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point ≤
      28 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  Elkies28.K28LocalizedDefectEndpoint.rank_le_twenty_eight_add_evaluationKernel_of_rows
    fiveRestriction five_nsCertificate five_le_rank_fiveRestriction hrows

/-- The remaining unconditional arithmetic inputs are precisely the complete
ordinary principal rows and vanishing of the actual localized evaluation kernel. -/
theorem rank_elkies28_of_rows_and_zero_evaluationKernel
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0)
    (hdefect : LinearMap.ker characterEvaluation = ⊥) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28LocalizedDefectEndpoint.rank_of_rows_and_zero_evaluationKernel
    fiveRestriction five_nsCertificate five_le_rank_fiveRestriction hrows hdefect

end
end Elkies28.K28LocalizedFiveEndpoint

#print sig Elkies28.K28LocalizedFiveEndpoint.five_nsCertificate
#print sig Elkies28.K28LocalizedFiveEndpoint.finrank_V0_le_fifteen_add_evaluationKernel_of_rows
#print sig Elkies28.K28LocalizedFiveEndpoint.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_rows
#print sig Elkies28.K28LocalizedFiveEndpoint.rank_elkies28_of_rows_and_zero_evaluationKernel
assert_axioms_only Elkies28.K28LocalizedFiveEndpoint.five_nsCertificate
assert_axioms_only Elkies28.K28LocalizedFiveEndpoint.finrank_V0_le_fifteen_add_evaluationKernel_of_rows
assert_axioms_only Elkies28.K28LocalizedFiveEndpoint.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_rows
assert_axioms_only Elkies28.K28LocalizedFiveEndpoint.rank_elkies28_of_rows_and_zero_evaluationKernel
