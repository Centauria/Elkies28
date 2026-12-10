import K28PresentedStructure

/-!
# Actual full signed presentation: numerical certificate boundary

The full primitive-relation certificate identifies the absolute selected-minor
determinant divided by `d`.  The native strict LU bound states
`|det B| < 2^21 * d`.  Its mathematical interface is the theorem in
`K28ExactCRTIndex`; no floating-point theorem or class number is assumed here.

The primitive certificate itself is still not kernel-reified as a single
92,638-wide Bezout expression.  All conclusions below therefore name the exact
arithmetic premises they consume; they are not a pretend literal `native_decide`.
-/

namespace Elkies28.K28ActualPresentedCard

open K28IntegralKernelObstruction K28ModFourConsequence
open K28PresentedStructure

noncomputable section

/-- The actual matrix has finite quotient from its selected maximal minor. -/
theorem presented_finite {s : Fin 92638 → Fin 149155}
    (hB : (K28SelectedRowLattice.selectedMatrix s).det ≠ 0) : Finite Presented :=
  K28SelectedRowLattice.finite_fullMatrixRelations_of_selected_nonzero hB

/-- Once the independent numerical certificate is expressed as the displayed
strict integer inequality, the actual global index is `2^20`. -/
theorem k28_presented_card_of_certificate
    {s : Fin 92638 → Fin 149155} {r : Fin 149155} {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (K28SelectedRowLattice.selectedMatrix s).det ≠ 0)
    (hrel : Matrix.vecMul c (K28SelectedRowLattice.selectedMatrix s) = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (hbound : (K28SelectedRowLattice.selectedMatrix s).det.natAbs < 2 ^ 21 * d.natAbs) :
    Nat.card Presented = 2 ^ 20 :=
  K28ExactCRTIndex.presented_card_of_det_lt s r hB hrel hprimitive hd
    rank_exact hbound

/-- Complete odd-primary conclusion of the signed presentation, parametric in
precisely the strict determinant and primitive-row premises. -/
theorem k28_complete_presentation_of_certificate
    {s : Fin 92638 → Fin 149155} {r : Fin 149155} {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (K28SelectedRowLattice.selectedMatrix s).det ≠ 0)
    (hrel : Matrix.vecMul c (K28SelectedRowLattice.selectedMatrix s) = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (hbound : (K28SelectedRowLattice.selectedMatrix s).det.natAbs < 2 ^ 21 * d.natAbs) :
    Presented ≃+ (Fin 20 → ZMod 2) := by
  obtain ⟨e⟩ := equivalence (k28_presented_card_of_certificate hB hrel hprimitive hd hbound)
  exact e

end
end Elkies28.K28ActualPresentedCard

#print sig Elkies28.K28ActualPresentedCard.k28_presented_card_of_certificate
#print sig Elkies28.K28ActualPresentedCard.k28_complete_presentation_of_certificate
#print axioms Elkies28.K28ActualPresentedCard.k28_presented_card_of_certificate
#print axioms Elkies28.K28ActualPresentedCard.k28_complete_presentation_of_certificate
assert_axioms_only Elkies28.K28ActualPresentedCard.k28_presented_card_of_certificate
  Elkies28.K28ActualPresentedCard.k28_complete_presentation_of_certificate
