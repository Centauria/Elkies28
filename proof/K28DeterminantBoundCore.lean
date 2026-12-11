import K28PrimitiveRowIndex
import K28OddPrimaryClosure
import K28ProjectedRank
import K28Audit.AxiomCheck
import Mathlib.FieldTheory.Finiteness

/-!
# Bounded selected-minor index interface

An exact mod-two rank gives the lower bound. Together with the primitive
selected-row relation, a strict determinant bound identifies
the full signed row presentation.  No mod-four or CRT certificate is needed.
-/
namespace Elkies28.K28DeterminantBoundCore

open scoped Matrix BigOperators
open Elkies28.K28IntegralKernelObstruction
open Elkies28.K28ModFourConsequence
open K28PrimitiveRowIndex
open K28SelectedRowLattice

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 800000

/-- Reuse the reduction map from `K28ModFourConsequence`; no mod-four
certificate is needed to map the integral presentation to this quotient. -/

private theorem modTwoQuotient_card_of_rank : Nat.card (ModTwoQuotient FullData.A) =
    2 ^ (92638 - (FullData.A.map (Int.castRingHom (ZMod 2))).rank) := by
  have hp : Module.finrank (ZMod 2) (ModTwoQuotient FullData.A) +
      Module.finrank (ZMod 2) (modTwoRows FullData.A) =
      Module.finrank (ZMod 2) (Fin 92638 → ZMod 2) :=
    (modTwoRows FullData.A).finrank_quotient_add_finrank
  have hr : Module.finrank (ZMod 2) (modTwoRows FullData.A) =
      (FullData.A.map (Int.castRingHom (ZMod 2))).rank := by
    unfold modTwoRows
    rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row]
  rw [hr, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hp
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  congr 1
  omega

/-- One selected square and one primitive extra row, together with separating
coordinates and the strict primitive-index bound, determine the cardinality. -/
theorem presented_card_of_det_lt
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0)
    (hrel : Matrix.vecMul c (selectedMatrix s) = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (free : Fin 20 → Fin 92638)
    (hsep : Separates FullData.A free)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hb : (selectedMatrix s).det.natAbs < 2 ^ 21 * d.natAbs) :
    Nat.card Presented = 2 ^ 20 := by
  letI : Finite (OrdinaryCoordinates ⧸ selectedRelations s) :=
    finite_selected_row_quotient s hB
  let π := Submodule.mapQ (selectedRelations s) fullMatrixRelations
    (LinearMap.id : OrdinaryCoordinates →ₗ[ℤ] OrdinaryCoordinates)
    (by simpa only [Submodule.comap_id] using selectedRelations_le_fullMatrixRelations s)
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨v, rfl⟩ := fullMatrixRelations.mkQ_surjective x
    exact ⟨(selectedRelations s).mkQ v, rfl⟩
  letI : Finite Presented := Finite.of_surjective π hπ
  have hcardpos : 0 < Nat.card Presented := Nat.card_pos
  have hup := natCard_fullMatrixRelations_mul_natAbs_dvd_selected_det
    s r c hB hrel hprimitive hd
  have hlt : Nat.card Presented < 2 ^ 21 :=
    Nat.lt_of_mul_lt_mul_right ((Nat.le_of_dvd (Int.natAbs_pos.mpr hB) hup).trans_lt hb)
  have hmodcard : Nat.card (ModTwoQuotient FullData.A) = 2 ^ 20 := by
    rw [modTwoQuotient_card_of_rank, hRank]
  have hlower := AddSubgroup.card_dvd_of_surjective
    (f := (K28ModFourConsequence.reduceQuotient FullData.A).toAddMonoidHom)
      (K28ModFourConsequence.reduceQuotient_surjective FullData.A)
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

theorem actual_separates : Separates FullData.A K28ProjectedRank.dropCol :=
  K28ProjectedRank.eq_zero_of_mulVec_of_drop_zero

/-- The checked projected separation specializes the core theorem. -/
theorem presented_card_of_det_lt_actual
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    {c : OrdinaryCoordinates} {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0)
    (hrel : Matrix.vecMul c (selectedMatrix s) = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ,
      u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hb : (selectedMatrix s).det.natAbs < 2 ^ 21 * d.natAbs) :
    Nat.card Presented = 2 ^ 20 :=
  presented_card_of_det_lt s r hB hrel hprimitive hd K28ProjectedRank.dropCol
    actual_separates hRank hb

#print sig presented_card_of_det_lt
#print sig presented_card_of_det_lt_actual
#print axioms presented_card_of_det_lt
#print axioms presented_card_of_det_lt_actual
assert_axioms_only presented_card_of_det_lt presented_card_of_det_lt_actual

end
end Elkies28.K28DeterminantBoundCore
