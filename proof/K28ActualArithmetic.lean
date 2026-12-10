import K28OrdinarySemanticCompat
import K28AnalyticClassNumber
import K28Audit.AxiomCheck

namespace Elkies28.K28ActualArithmetic

open Elkies28.K28IntegralKernelObstruction


/-- Conditional only on the ordinary row-relations and ordinary surjectivity
from the original project. This does not assert ordinary kernel exactness. -/
theorem actual_kernel_eq_of_rows_and_surjective
    (hcard : Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) =
      Nat.card OrdinaryClassGroup28)
    (hrows : ∀ i, Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective Elkies28.K28OrdinaryPresentation.ordinaryPi) :
    fullMatrixRelations = LinearMap.ker Elkies28.K28OrdinaryPresentation.ordinaryPi :=
  (K28OrdinarySemanticCompat.produced_literal_kernel_criterion hrows hpi).mpr hcard


/-- The same terminal connector, parameterized by the actual class number. -/
theorem actual_kernel_eq_of_classNumber
    (hpresented : Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) = 1048576)
    (hclass : NumberField.classNumber K28Cubic.K = 1048576)
    (hrows : ∀ i, Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective Elkies28.K28OrdinaryPresentation.ordinaryPi) :
    fullMatrixRelations = LinearMap.ker Elkies28.K28OrdinaryPresentation.ordinaryPi := by
  apply actual_kernel_eq_of_rows_and_surjective _ hrows hpi
  rw [hpresented]
  exact K28AnalyticClassNumber.natCard_ordinaryClassGroup.trans hclass |>.symm

end Elkies28.K28ActualArithmetic

#print sig Elkies28.K28ActualArithmetic.actual_kernel_eq_of_rows_and_surjective
#print axioms Elkies28.K28ActualArithmetic.actual_kernel_eq_of_rows_and_surjective
assert_axioms_only Elkies28.K28ActualArithmetic.actual_kernel_eq_of_rows_and_surjective
