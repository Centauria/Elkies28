import K28ModFourCertificate
import K28ParityCertificate
import K28ProjectedRank
import K28ModFourConsequence
import K28Audit.AxiomCheck

/-!
# Literal mod-four consequences

The doubled-selector identity and the exact binary rank are checked by the
imported arithmetic certificates. They imply finiteness and the full
**2-primary** structure. Odd torsion is not ruled out by this argument.
-/

namespace Elkies28.K28ActualModFourMath

open K28ModFourChecker K28ModFourInput K28ModFourConsequence K28ProjectedRank

private theorem checked_of_product (w : Nat → Mask) (drops : List Nat)
    (hlen : drops.length = 20) (hnodup : drops.Nodup)
    (hkeep : ∀ t : Fin 20, (FullData.keep (dropCol t)).val = drops[t.val]'(by omega))
    (hprod : ((literalWeights w).map (Int.castRingHom (ZMod 4))) *
      (FullData.A.map (Int.castRingHom (ZMod 4))) =
      (fun t j => lane (selectorMask drops (FullData.keep j).val) t.val :
        Matrix (Fin 20) (Fin 92638) (ZMod 4))) :
    Checked FullData.A dropCol (literalWeights w) := by
  change _ * _ = _
  rw [hprod]
  apply Matrix.ext
  intro t j
  rw [selectorMask_lane hnodup (⟨t.val, by omega⟩ : Fin drops.length)]
  change (if (FullData.keep j).val = drops[t.val]'(by omega) then 2 else 0) = _
  rw [← hkeep t]
  have he : (FullData.keep j).val = (FullData.keep (dropCol t)).val ↔ j = dropCol t :=
    ⟨fun h => FullData.keep_injective (Fin.ext h),
      fun h => congrArg (fun j => (FullData.keep j).val) h⟩
  rw [if_congr he rfl rfl]
  by_cases h : j = dropCol t <;> simp [h]

/-- The checked row combinations give twice the selected coordinates modulo four. -/
theorem literal_checked : Checked FullData.A dropCol (literalWeights K28FourData.weights) := by
  refine checked_of_product K28FourData.weights K28FourData.rawDrops
    (by decide +kernel) (by decide +kernel) ?_ K28FourData.literal_product
  intro t
  rw [dropCol_eq_get]
  fin_cases t <;> decide +kernel

private theorem literal_separates : Separates FullData.A dropCol :=
  eq_zero_of_mulVec_of_drop_zero

/-- Finiteness of the quotient by all literal signed rows. -/
theorem finite_literal : Finite Presented :=
  fullMatrixRelations_finite dropCol _ literal_separates literal_checked

/-- The signed relation matrix has full rational column rank. -/
theorem literal_rational_rank : (FullData.A.map (Int.castRingHom ℚ)).rank = 92638 :=
  fullMatrix_rational_rank dropCol _ literal_separates literal_checked

/-- Exact right-kernel rank over the integers. -/
theorem literal_right_kernel_eq_bot : LinearMap.ker FullData.A.mulVecLin = ⊥ :=
  fullMatrix_right_kernel_eq_bot dropCol _ literal_separates literal_checked

/-- A complete presentation of the actual 2-primary component, not the whole quotient. -/
noncomputable def literal_twoPrimary_equiv :
    AddCommGroup.primaryComponent Presented 2 ≃+ (Fin 20 → ZMod 2) :=
  fullMatrix_twoPrimary_equiv dropCol _ literal_separates literal_checked K28ParityData.literal_rank

/-- The 2-primary component has order exactly `2^20`. -/
theorem literal_twoPrimary_card : Nat.card (AddCommGroup.primaryComponent Presented 2) = 2 ^ 20 :=
  fullMatrix_twoPrimary_card dropCol _ literal_separates literal_checked K28ParityData.literal_rank

#print sig literal_checked
#print sig finite_literal
#print sig literal_rational_rank
#print sig literal_right_kernel_eq_bot
#print sig literal_twoPrimary_equiv
#print sig literal_twoPrimary_card
#print axioms literal_checked
#print axioms finite_literal
#print axioms literal_rational_rank
#print axioms literal_right_kernel_eq_bot
#print axioms literal_twoPrimary_equiv
#print axioms literal_twoPrimary_card
assert_axioms_only literal_checked finite_literal literal_rational_rank
  literal_right_kernel_eq_bot literal_twoPrimary_equiv literal_twoPrimary_card

end Elkies28.K28ActualModFourMath
