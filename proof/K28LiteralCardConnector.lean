import K28OrdinarySemanticCompat
import K28AnalyticClassNumber
import K28Audit.AxiomCheck

/-! Conditional interfaces for the exact cardinality of the actual signed
presented quotient. Neither the matrix cardinal nor the genuine class number is
postulated or proved here. -/
namespace Elkies28.K28LiteralCardConnector

open K28IntegralKernelObstruction

/-- A natural number gives a nonzero cardinality exactly when this quotient is
finite and has that cardinality. This separation matters since `Nat.card` is
zero on infinite types. -/
theorem finite_and_card_of_presented_card {n : ℕ} (hn : n ≠ 0)
    (hpresented : Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) = n) :
    Finite (OrdinaryCoordinates ⧸ fullMatrixRelations) ∧
      Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) = n := by
  refine ⟨Nat.finite_of_card_ne_zero ?_, hpresented⟩
  exact hpresented ▸ hn

/-- Convert an exact presented-quotient cardinal and an independent exact
ordinary class number to the cardinal input of the existing real-object
criterion. The numerator `n` is the same on both sides; no subgroup-index or
regulator rescaled index is passed backwards. -/
theorem presented_card_eq_actual_class_card {n : ℕ}
    (hpresented : Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) = n)
    (hclass : NumberField.classNumber K28Cubic.K = n) :
    Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) = Nat.card OrdinaryClassGroup28 := by
  rw [hpresented, K28AnalyticClassNumber.natCard_ordinaryClassGroup, hclass]

/-- The terminal connector remains explicitly conditional on the two unrelated
red-node inputs, all-row relations and surjectivity of `ordinaryPi`. The new
arithmetic supplies only its cardinal premise. -/
theorem actual_kernel_eq_of_rows_and_surjective {n : ℕ}
    (hpresented : Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) = n)
    (hclass : NumberField.classNumber K28Cubic.K = n)
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    fullMatrixRelations = LinearMap.ker K28OrdinaryPresentation.ordinaryPi :=
  (K28OrdinarySemanticCompat.produced_literal_kernel_criterion hrows hpi).2
    (presented_card_eq_actual_class_card hpresented hclass)

#print sig presented_card_eq_actual_class_card
#print sig actual_kernel_eq_of_rows_and_surjective
#print axioms presented_card_eq_actual_class_card
#print axioms actual_kernel_eq_of_rows_and_surjective
assert_axioms_only presented_card_eq_actual_class_card actual_kernel_eq_of_rows_and_surjective

end Elkies28.K28LiteralCardConnector
