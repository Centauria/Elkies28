import K28ExactCRTIndex

/-!
# Actual full signed presentation: numerical certificate boundary

The primitive relation proves an index-divisibility statement, not the value
of the selected determinant. The external replay additionally bounds that
determinant. These results are not kernel-reified here: every arithmetic
premise is explicit, including the literal mod-two rank. No class-group
hypothesis is used.
-/

namespace Elkies28.K28ActualPresentedCard

open K28IntegralKernelObstruction K28ModFourConsequence K28SelectedRowLattice
open scoped Matrix BigOperators

noncomputable section

/-- The actual matrix has finite quotient from its selected maximal minor. -/
theorem presented_finite {s : Fin 92638 → Fin 149155}
    (hB : (K28SelectedRowLattice.selectedMatrix s).det ≠ 0) : Finite Presented := by
  letI : Finite (OrdinaryCoordinates ⧸ selectedRelations s) := finite_selected_row_quotient s hB
  let π := Submodule.mapQ (selectedRelations s) fullMatrixRelations
    (LinearMap.id : OrdinaryCoordinates →ₗ[ℤ] OrdinaryCoordinates)
    (by simpa only [Submodule.comap_id] using selectedRelations_le_fullMatrixRelations s)
  apply Finite.of_surjective π
  intro x
  obtain ⟨v, rfl⟩ := fullMatrixRelations.mkQ_surjective x
  exact ⟨(selectedRelations s).mkQ v, rfl⟩

/-- Once the independent numerical certificate is expressed as the displayed
strict integer inequality, the actual global index is `2^20`. -/
theorem k28_presented_card_of_certificate
    {s : Fin 92638 → Fin 149155} {r : Fin 149155} {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (K28SelectedRowLattice.selectedMatrix s).det ≠ 0)
    (hrel : Matrix.vecMul c (K28SelectedRowLattice.selectedMatrix s) = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (hrank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hbound : (K28SelectedRowLattice.selectedMatrix s).det.natAbs < 2 ^ 21 * d.natAbs) :
    Nat.card Presented = 2 ^ 20 :=
  K28ExactCRTIndex.presented_card_of_det_lt s r hB hrel hprimitive hd hrank hbound

/-- Complete odd-primary conclusion of the signed presentation, parametric in
precisely the strict determinant and primitive-row premises. -/
def k28_complete_presentation_of_certificate
    {s : Fin 92638 → Fin 149155} {r : Fin 149155} {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (K28SelectedRowLattice.selectedMatrix s).det ≠ 0)
    (hrel : Matrix.vecMul c (K28SelectedRowLattice.selectedMatrix s) = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (hrank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hbound : (K28SelectedRowLattice.selectedMatrix s).det.natAbs < 2 ^ 21 * d.natAbs) :
    Presented ≃+ (Fin 20 → ZMod 2) :=
  K28ExactCRTIndex.presented_equiv_of_card_and_rank
    (k28_presented_card_of_certificate hB hrel hprimitive hd hrank hbound) hrank

end
end Elkies28.K28ActualPresentedCard

#print sig Elkies28.K28ActualPresentedCard.presented_finite
#print axioms Elkies28.K28ActualPresentedCard.presented_finite
#print sig Elkies28.K28ActualPresentedCard.k28_presented_card_of_certificate
#print sig Elkies28.K28ActualPresentedCard.k28_complete_presentation_of_certificate
#print axioms Elkies28.K28ActualPresentedCard.k28_presented_card_of_certificate
#print axioms Elkies28.K28ActualPresentedCard.k28_complete_presentation_of_certificate
assert_axioms_only Elkies28.K28ActualPresentedCard.presented_finite
  Elkies28.K28ActualPresentedCard.k28_presented_card_of_certificate
  Elkies28.K28ActualPresentedCard.k28_complete_presentation_of_certificate
