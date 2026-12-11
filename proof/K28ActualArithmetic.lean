import K28OrdinarySemanticCompat
import K28AnalyticClassNumber
import K28Audit.AxiomCheck

namespace Elkies28.K28ActualArithmetic

open Elkies28.K28IntegralKernelObstruction

/-- The cardinality comparison is a separate arithmetic input. The ordinary
row relations and surjectivity alone do not prove the literal kernel equality. -/
theorem actual_kernel_eq_of_rows_and_surjective
    (hcard : Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) =
      Nat.card OrdinaryClassGroup28)
    (hrows : ∀ i, Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective Elkies28.K28OrdinaryPresentation.ordinaryPi) :
    fullMatrixRelations = LinearMap.ker Elkies28.K28OrdinaryPresentation.ordinaryPi :=
  (K28OrdinarySemanticCompat.produced_literal_kernel_criterion hrows hpi).mpr hcard


/-- The same terminal connector with an arbitrary common natural cardinality.
Neither of the two cardinal inputs is supplied by this interface. -/
theorem actual_kernel_eq_of_classNumber {n : ℕ}
    (hpresented : Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) = n)
    (hclass : NumberField.classNumber K28Cubic.K = n)
    (hrows : ∀ i, Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective Elkies28.K28OrdinaryPresentation.ordinaryPi) :
    fullMatrixRelations = LinearMap.ker Elkies28.K28OrdinaryPresentation.ordinaryPi := by
  apply actual_kernel_eq_of_rows_and_surjective _ hrows hpi
  rw [hpresented]
  exact K28AnalyticClassNumber.natCard_ordinaryClassGroup.trans hclass |>.symm

end Elkies28.K28ActualArithmetic

#print sig Elkies28.K28ActualArithmetic.actual_kernel_eq_of_rows_and_surjective
#print sig Elkies28.K28ActualArithmetic.actual_kernel_eq_of_classNumber
#print axioms Elkies28.K28ActualArithmetic.actual_kernel_eq_of_rows_and_surjective
#print axioms Elkies28.K28ActualArithmetic.actual_kernel_eq_of_classNumber
assert_axioms_only Elkies28.K28ActualArithmetic.actual_kernel_eq_of_rows_and_surjective
  Elkies28.K28ActualArithmetic.actual_kernel_eq_of_classNumber
