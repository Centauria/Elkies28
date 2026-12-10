import K28ExactGlobalIndex
import K28FiniteTwoIndex
import K28PrimitiveRowIndex
import K28Audit.AxiomCheck

/-!
# Assembly of an exact primitive relation with an independently checked CRT quotient.

There are no literal arithmetic inputs in this file: its explicit hypotheses are
precisely the primitive relation and the exact, independently reconstructed CRT
quotient. It supplies no numerical certificate by itself.
-/
namespace Elkies28.K28ExactCRTIndex

set_option maxRecDepth 1200

open K28IntegralKernelObstruction K28ModFourConsequence
open K28SelectedRowLattice K28PrimitiveRowIndex

noncomputable section

/-- `gcd(d, entries of c) = 1` plus an exact relation gives the full quotient
index dividing `det B / d`. -/
theorem fullMatrix_card_dvd_det_div_denom
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0)
    (hrel : Matrix.vecMul c (selectedMatrix s) = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d) :
    Nat.card Presented ∣ (selectedMatrix s).det.natAbs / d.natAbs := by
  have hdiv := natCard_fullMatrixRelations_mul_natAbs_dvd_selected_det
    s r c hB hrel hprimitive hd
  have hden : 0 < d.natAbs := Int.natAbs_pos.mpr (ne_of_gt hd)
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨k, ?_⟩
  calc
    (selectedMatrix s).det.natAbs / d.natAbs =
        (Nat.card Presented * d.natAbs * k) / d.natAbs := congrArg (· / d.natAbs) hk
    _ = (Nat.card Presented * k * d.natAbs) / d.natAbs := by rw [mul_right_comm]
    _ = Nat.card Presented * k := Nat.mul_div_cancel _ hden

/-- The exact signed matrix primitive/CRT certificate makes the row quotient
finite and identifies it. Requires the instance from the mod-four certificate;
not a native_decide computation. -/
theorem presented_card_exact
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    (free : Fin 20 → Fin 92638)
    {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0)
    (hrel : Matrix.vecMul c (selectedMatrix s) = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hCRT : (selectedMatrix s).det.natAbs / d.natAbs = 2 ^ 20) :
    Nat.card Presented = 2 ^ 20 := by
  haveI : Finite Presented := K28ExactGlobalIndex.presentedFinite free W hsep hliteralmod4
  apply K28ExactGlobalIndex.presented_card_of_index_dvd free W hsep hliteralmod4 hRank
  have h := fullMatrix_card_dvd_det_div_denom s r hB hrel hprimitive hd
  rw [hCRT] at h
  exact h

/-- Only the mod-two rank and the selected minor are needed for the exact index.
The strict bound is on the absolute determinant, *before* division by `d`. -/
theorem presented_card_of_det_lt
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0)
    (hrel : Matrix.vecMul c (selectedMatrix s) = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hbound : (selectedMatrix s).det.natAbs < 2 ^ 21 * d.natAbs) :
    Nat.card Presented = 2 ^ 20 := by
  letI : Finite (OrdinaryCoordinates ⧸ selectedRelations s) := finite_selected_row_quotient s hB
  let π := Submodule.mapQ (selectedRelations s) fullMatrixRelations
    (LinearMap.id : OrdinaryCoordinates →ₗ[ℤ] OrdinaryCoordinates)
    (by simpa only [Submodule.comap_id] using selectedRelations_le_fullMatrixRelations s)
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨v, rfl⟩ := fullMatrixRelations.mkQ_surjective x
    exact ⟨(selectedRelations s).mkQ v, rfl⟩
  letI : Finite Presented := Finite.of_surjective π hπ
  have hcardpos : 0 < Nat.card Presented := Nat.card_pos
  have hup := natCard_fullMatrixRelations_mul_natAbs_dvd_selected_det s r c hB hrel hprimitive hd
  have hlt : Nat.card Presented < 2 ^ 21 :=
    Nat.lt_of_mul_lt_mul_right ((Nat.le_of_dvd (Int.natAbs_pos.mpr hB) hup).trans_lt hbound)
  have hmodcard : Nat.card (ModTwoQuotient FullData.A) = 2 ^ 20 := by
    rw [K28FiniteTwoIndex.modTwoQuotient_card_of_rank, hRank, Fintype.card_fin]
  have hlower := AddSubgroup.card_dvd_of_surjective
    (f := (reduceQuotient FullData.A).toAddMonoidHom) (reduceQuotient_surjective FullData.A)
  change Nat.card (ModTwoQuotient FullData.A) ∣ Nat.card Presented at hlower
  rw [hmodcard] at hlower
  obtain ⟨k, hk⟩ := hlower
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact hcardpos.ne' hk
  have hk1 : k = 1 := by
    by_contra h
    have hkl : 2 ≤ k := by omega
    have hle := Nat.mul_le_mul_left (2 ^ 20) hkl
    rw [← hk] at hle
    exact (not_lt_of_ge (by simpa only [pow_succ (2 : ℕ) 20] using hle)) hlt
  rw [hk, hk1, mul_one]

/-- When the signed presentation has the same cardinality as its modulo-two
quotient, the actual reduction map is an additive isomorphism. This construction
needs no mod-four hypotheses. -/
noncomputable def presented_equiv_of_card_and_rank
    (hc : Nat.card Presented = 2 ^ 20)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618) :
    Presented ≃+ (Fin 20 → ZMod 2) := by
  haveI : Finite Presented := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  have hmodcard : Nat.card (ModTwoQuotient FullData.A) = 2 ^ 20 := by
    rw [K28FiniteTwoIndex.modTwoQuotient_card_of_rank, hRank, Fintype.card_fin]
  let f : Presented →+ ModTwoQuotient FullData.A := (reduceQuotient FullData.A).toAddMonoidHom
  have hf : Function.Surjective f := reduceQuotient_surjective FullData.A
  have he : Presented ≃+ ModTwoQuotient FullData.A :=
    AddEquiv.ofBijective f (hf.bijective_of_nat_card_le (by rw [hc, hmodcard]))
  have hdim := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := ModTwoQuotient FullData.A)
  rw [hmodcard, Nat.card_zmod] at hdim
  have hdim' : Module.finrank (ZMod 2) (ModTwoQuotient FullData.A) = 20 :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) hdim.symm
  exact he.trans (LinearEquiv.ofFinrankEq _ _ (by
    rw [hdim', Module.finrank_fintype_fun_eq_card, Fintype.card_fin])).toAddEquiv

#print sig presented_equiv_of_card_and_rank
#print axioms presented_equiv_of_card_and_rank
assert_axioms_only presented_equiv_of_card_and_rank

#print sig presented_card_of_det_lt
#print axioms presented_card_of_det_lt
assert_axioms_only presented_card_of_det_lt

#print sig fullMatrix_card_dvd_det_div_denom
#print sig presented_card_exact
#print axioms fullMatrix_card_dvd_det_div_denom
#print axioms presented_card_exact
assert_axioms_only fullMatrix_card_dvd_det_div_denom presented_card_exact

end
end Elkies28.K28ExactCRTIndex