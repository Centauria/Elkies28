import K28RowCyclicSaturation
import K28Audit.AxiomCheck
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Ideal.Operations

/-! # Primitive extension of an actual square selected-row lattice

An exact integer relation `c B = d a`, with a Bezout proof primitivizing the
entire coefficient vector `(d, c)`, gives exact relative index `d`.  This file
only supplies the resulting determinant divisibility; it does not assert a
numerical determinant, a completed global index, or CRT. -/

namespace Elkies28.K28PrimitiveRowIndex

open scoped Matrix BigOperators
open K28SelectedRowLattice
open K28IntegralKernelObstruction
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-- A generator whose multiples enter `B` precisely on `N`-multiples has
relative index `N`. -/
theorem relIndex_sup_span_singleton_of_minimal_multiple
    {E : Type*} [AddCommGroup E]
    (B : Submodule ℤ E) (a : E) {N : ℕ}
    (hN : (N : ℤ) • a ∈ B)
    (hminimal : ∀ z : ℤ, z • a ∈ B → (N : ℤ) ∣ z) :
    B.toAddSubgroup.relIndex (B ⊔ ℤ ∙ a).toAddSubgroup = N := by
  let C := B ⊔ ℤ ∙ a
  let aC : C := ⟨a, Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)⟩
  let Q := C ⧸ B.toAddSubgroup.addSubgroupOf C.toAddSubgroup
  let φ := zmultiplesHom Q (QuotientAddGroup.mk aC)
  have hsur : Function.Surjective φ := by
    intro q
    refine QuotientAddGroup.induction_on q ?_
    rintro ⟨x, hx⟩
    have hx' : x ∈ B ⊔ ℤ ∙ a := hx
    rw [Submodule.mem_sup] at hx'
    obtain ⟨b, hb, y, hy, hxy⟩ := hx'
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨z, rfl⟩ := hy
    use z
    let bC : C := ⟨b, Submodule.mem_sup_left hb⟩
    have hbzero : (QuotientAddGroup.mk bC : Q) = 0 :=
      (QuotientAddGroup.eq_zero_iff bC).2 hb
    change z • (QuotientAddGroup.mk aC : Q) = QuotientAddGroup.mk (⟨x, hx⟩ : C)
    have heq : (⟨x, hx⟩ : C) = bC + z • aC := Subtype.ext (by
      change x = b + z • a
      exact hxy.symm)
    rw [heq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, hbzero, zero_add]
  have hker : φ.ker = AddSubgroup.zmultiples (N : ℤ) := by
    ext z
    rw [AddMonoidHom.mem_ker]
    change (z • (QuotientAddGroup.mk aC : Q) = 0) ↔ z ∈ AddSubgroup.zmultiples (N : ℤ)
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hz
      have hzB : z • a ∈ B := by
        change z • aC ∈ B.comap C.subtype at hz
        exact hz
      obtain ⟨k, hk⟩ := hminimal z hzB
      exact ⟨k, by simpa [mul_comm] using hk.symm⟩
    · rintro ⟨k, hk⟩
      change z • aC ∈ B.comap C.subtype
      have hzB : z • a ∈ B := by
        have hz' : z = (N : ℤ) * k := by
          simpa [mul_comm] using hk.symm
        rw [hz', mul_comm, mul_smul]
        exact B.smul_mem k hN
      exact hzB
  let e : ZMod N ≃+ Q := (Int.quotientZMultiplesNatEquivZMod N).symm.trans <|
    QuotientAddGroup.liftEquiv (AddSubgroup.zmultiples (N : ℤ)) hsur hker.symm
  exact (Nat.card_congr e).symm.trans (Nat.card_zmod N)
/-- Combine the exact relative-index formula with the full-rank determinant formula. -/
theorem natCard_selected_row_sup_singleton_mul_natAbs (s : Fin 92638 → Fin 149155)
    (a c : OrdinaryCoordinates) {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0) (hrel : c ᵥ* selectedMatrix s = d • a)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ, u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d) :
    Nat.card (OrdinaryCoordinates ⧸ selectedRelations s ⊔ ℤ ∙ a) * d.natAbs =
      (selectedMatrix s).det.natAbs := by
  have hindex : (selectedRelations s).toAddSubgroup.relIndex
      (selectedRelations s ⊔ ℤ ∙ a).toAddSubgroup = d.natAbs := by
    apply relIndex_sup_span_singleton_of_minimal_multiple (selectedRelations s) a
    · have hrelmem : c ᵥ* selectedMatrix s ∈ selectedRelations s := by
        apply (Submodule.mem_span_range_iff_exists_fun ℤ).2
        refine ⟨c, ?_⟩
        change ∑ i, c i • selectedMatrix s i = c ᵥ* selectedMatrix s
        simpa only [smul_eq_mul] using (Matrix.vecMul_eq_sum c (selectedMatrix s)).symm
      simpa only [Int.natCast_natAbs, abs_of_pos hd, hrel] using hrelmem
    · intro z hz
      obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hz
      have hzB : ∃ k, k ᵥ* selectedMatrix s = z • a := ⟨k, by
        change ∑ i, k i • selectedMatrix s i = z • a at hk
        rw [← Matrix.vecMul_eq_sum] at hk
        exact hk⟩
      rw [Int.natCast_natAbs, abs_of_pos hd]
      exact K28RowCyclicSaturation.denominator_divides_of_smul_mem_span
        (selectedMatrix s) a c hB hrel hprimitive hzB
  have hmul := AddSubgroup.relIndex_mul_index
    (show (selectedRelations s).toAddSubgroup ≤
      (selectedRelations s ⊔ ℤ ∙ a).toAddSubgroup from
        (show selectedRelations s ≤ selectedRelations s ⊔ ℤ ∙ a from le_sup_left))
  rw [hindex] at hmul
  change d.natAbs * Nat.card (OrdinaryCoordinates ⧸ selectedRelations s ⊔ ℤ ∙ a) =
    Nat.card (OrdinaryCoordinates ⧸ selectedRelations s) at hmul
  have hbase := natCard_selected_row_quotient s (B := selectedMatrix s) rfl hB
  rw [hbase] at hmul
  exact (Nat.mul_comm (Nat.card (OrdinaryCoordinates ⧸ selectedRelations s ⊔ ℤ ∙ a)) d.natAbs).trans hmul

/-- In particular, one primitive exact row bounds the full all-rows quotient. -/
theorem natCard_fullMatrixRelations_dvd_primitive_selected_row_removal
    (s : Fin 92638 → Fin 149155) (a c : OrdinaryCoordinates) {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0) (hrel : c ᵥ* selectedMatrix s = d • a)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ, u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d) (ha : a ∈ fullMatrixRelations) :
    Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) * d.natAbs ∣
      (selectedMatrix s).det.natAbs := by
  rw [← natCard_selected_row_sup_singleton_mul_natAbs s a c hB hrel hprimitive hd]
  have hle : selectedRelations s ⊔ ℤ ∙ a ≤ fullMatrixRelations :=
    sup_le (selectedRelations_le_fullMatrixRelations s)
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 ha))
  exact Nat.mul_dvd_mul_right (AddSubgroup.index_dvd_of_le hle) d.natAbs

/-- Fully instantiating the primitive-divisibility interface with an actual literal row. -/
theorem natCard_fullMatrixRelations_mul_natAbs_dvd_selected_det
    (s : Fin 92638 → Fin 149155) (r : Fin 149155) (c : OrdinaryCoordinates) {d : ℤ}
    (hB : (selectedMatrix s).det ≠ 0) (hrel : c ᵥ* selectedMatrix s = d • FullData.A r)
    (hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ, u * d + ∑ j, v j * c j = 1)
    (hd : 0 < d) :
    Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) * d.natAbs ∣
      (selectedMatrix s).det.natAbs :=
  natCard_fullMatrixRelations_dvd_primitive_selected_row_removal
    s (FullData.A r) c hB hrel hprimitive hd (Submodule.subset_span ⟨r, rfl⟩)

#print sig relIndex_sup_span_singleton_of_minimal_multiple
#print sig natCard_selected_row_sup_singleton_mul_natAbs
#print sig natCard_fullMatrixRelations_dvd_primitive_selected_row_removal
#print sig natCard_fullMatrixRelations_mul_natAbs_dvd_selected_det
#print axioms relIndex_sup_span_singleton_of_minimal_multiple
#print axioms natCard_selected_row_sup_singleton_mul_natAbs
#print axioms natCard_fullMatrixRelations_mul_natAbs_dvd_selected_det
assert_axioms_only relIndex_sup_span_singleton_of_minimal_multiple
assert_axioms_only natCard_selected_row_sup_singleton_mul_natAbs
assert_axioms_only natCard_fullMatrixRelations_dvd_primitive_selected_row_removal
assert_axioms_only natCard_fullMatrixRelations_mul_natAbs_dvd_selected_det

end
end Elkies28.K28PrimitiveRowIndex
