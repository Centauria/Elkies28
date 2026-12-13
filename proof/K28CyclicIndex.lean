import K28RowCyclicSaturation
import K28PrimitiveRowIndex
import K28RowCyclicIndexGeneric
import K28MinorExponentIndex
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.QuotientGroup
import K28Audit.AxiomCheck

/-! A single primitive denominator determines the relative index after
adjoining one vector to a full-rank row lattice. This contains no numeric
matrix, no external receipt, and no ordinary-generation assumption. -/

namespace Elkies28.K28CyclicIndex

open scoped Matrix BigOperators

/-- A kmultiple belongs to an additive subgroup iff its image is zero in the
quotient. This helper avoids any finiteness assumption in either direction. -/
theorem smul_mem_iff_mk_eq_zero {V : Type*} [AddCommGroup V] (L : AddSubgroup V)
    (a : V) (k : ℤ) :
    k • a ∈ L ↔ k • (QuotientAddGroup.mk' L a) = 0 := by
  rw [← QuotientAddGroup.eq_zero_iff (x := (k • a))]
  simp

/-- Exact relative index of a cyclic enlargement. The input `hdvd` is an
integer kernel identity, not the conclusion about the index. -/
theorem relIndex_sup_zmultiples_eq_natAbs {V : Type*} [AddCommGroup V]
    (L : AddSubgroup V) (a : V) (d : ℤ)
    (hdvd : ∀ k : ℤ, k • a ∈ L ↔ d ∣ k) :
    L.relIndex (L ⊔ AddSubgroup.zmultiples a) = d.natAbs := by
  let q := QuotientAddGroup.mk' L
  have hqker : q.ker = L := QuotientAddGroup.ker_mk' L
  have hmapq : (L ⊔ AddSubgroup.zmultiples a).map q =
      AddSubgroup.zmultiples (q a) := by
    rw [AddSubgroup.map_sup, AddMonoidHom.map_zmultiples]
    simp only [q, QuotientAddGroup.map_mk'_self, bot_sup_eq]
  have horder : addOrderOf (q a) = d.natAbs := by
    apply GenericCyclicIndex.addOrderOf_mk_eq_natAbs_of_hasExactIntegerKernel
    exact hdvd
  rw [← hqker, AddSubgroup.relIndex_ker, hqker, hmapq, Nat.card_zmultiples, horder]
/-- The CofactorKernelCertificate gives the exact relative index between the
selected row lattice and the same lattice with `a` adjoined. This is the
standard three-level index calculation, not an assumption that `R=L`. -/
theorem selected_relIndex_sup_zmultiples {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℤ) (a : n → ℤ) (d : ℤ)
    (cert : GenericCyclicIndex.CofactorKernelCertificate B a d) :
    (Submodule.span ℤ (Set.range B)).toAddSubgroup.relIndex
      ((Submodule.span ℤ (Set.range B)).toAddSubgroup ⊔
        AddSubgroup.zmultiples a) = d.natAbs := by
  apply relIndex_sup_zmultiples_eq_natAbs
  intro k
  constructor
  · intro hk
    obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hk
    apply K28RowCyclicSaturation.denominator_divides_of_smul_mem_span
      B a cert.coefficients cert.det_ne_zero _ cert.bezout ⟨x, ?_⟩
    · ext j
      simpa [Matrix.vecMul_eq_sum, Pi.smul_apply, mul_comm] using cert.row_relation j
    · ext j
      simpa [Matrix.vecMul_eq_sum, Pi.smul_apply] using congrFun hx j
  · rintro ⟨k, rfl⟩
    show (d * k) • a ∈ Submodule.span ℤ (Set.range (fun i => B i))
    rw [mul_smul, smul_comm]
    have hrow : d • a = ∑ j, cert.coefficients j • (fun i => B i) j := by
      ext i
      simpa [Finset.sum_apply, Pi.smul_apply, mul_comm] using (cert.row_relation i).symm
    rw [hrow]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨j, rfl⟩

#print sig relIndex_sup_zmultiples_eq_natAbs
/-- A primitive integral row relation, combined with a certified lower and
upper bound, forces the entire selected superlattice and thus the full literal
quotient to have the given cardinal. The determinant and concrete matrix are
specifically those in `K28SelectedRowLattice` and `K28PrimitiveRowIndex`. -/
theorem natCard_fullMatrixRelations_eq_of_primitive_row_dvd_coefficient
    (s : Fin 92638 → Fin 149155) (r : Fin 149155)
    (c : Fin 92638 → ℤ) {d : ℤ} (hd : 0 < d)
    (hB : (K28SelectedRowLattice.selectedMatrix s).det ≠ 0)
    (hrel : ∑ i, c i • K28SelectedRowLattice.selectedMatrix s i = d • FullData.A r)
    (k : Fin 92638) (hcoprime : IsCoprime d (c k))
    (n : ℕ) (hn : n ∣ Nat.card (K28IntegralKernelObstruction.OrdinaryCoordinates ⧸
      K28IntegralKernelObstruction.fullMatrixRelations))
    (hbound : (K28SelectedRowLattice.selectedMatrix s).det.natAbs ≤ d.natAbs * n) :
    Nat.card (K28IntegralKernelObstruction.OrdinaryCoordinates ⧸
      K28IntegralKernelObstruction.fullMatrixRelations) = n := by
  let a := FullData.A r
  let B := K28SelectedRowLattice.selectedMatrix s
  have hrel' : c ᵥ* B = d • a := by
    ext j
    simpa only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply] using congrFun hrel j
  have hprimitive : ∃ u : ℤ, ∃ v : Fin 92638 → ℤ, u * d + ∑ j, v j * c j = 1 := by
    obtain ⟨v, w, hvw⟩ := hcoprime
    let f : Fin 92638 → ℤ := fun j => if j = k then w else 0
    have hf : ∑ j, f j * c j = w * c k := by
      rw [Finset.sum_eq_single k (fun j _ h => by simp [f, h]) (by simp)]
      simp [f]
    exact ⟨v, f, by rw [hf]; exact hvw⟩
  have hmul := K28PrimitiveRowIndex.natCard_fullMatrixRelations_mul_natAbs_dvd_selected_det
    s r c hB hrel' hprimitive hd
  have hpos : 0 < Nat.card (K28IntegralKernelObstruction.OrdinaryCoordinates ⧸
      K28IntegralKernelObstruction.fullMatrixRelations) := by
    have hnpos : 0 < d.natAbs * Nat.card (K28IntegralKernelObstruction.OrdinaryCoordinates ⧸
        K28IntegralKernelObstruction.fullMatrixRelations) := by
      exact Nat.pos_of_dvd_of_pos (by simpa [Nat.mul_comm] using hmul)
        (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hB))
    have hne : Nat.card (K28IntegralKernelObstruction.OrdinaryCoordinates ⧸
        K28IntegralKernelObstruction.fullMatrixRelations) ≠ 0 := by
      intro hz
      rw [hz, Nat.mul_zero] at hnpos
      exact (lt_irrefl 0 hnpos)
    exact Nat.pos_of_ne_zero hne
  have hdpos : 0 < d.natAbs := Int.natAbs_pos.mpr (ne_of_gt hd)
  apply Nat.le_antisymm
  · have hup : Nat.card (K28IntegralKernelObstruction.OrdinaryCoordinates ⧸
        K28IntegralKernelObstruction.fullMatrixRelations) * d.natAbs ≤ d.natAbs * n :=
      (Nat.le_of_dvd (by positivity) hmul).trans hbound
    have hup' : Nat.card (K28IntegralKernelObstruction.OrdinaryCoordinates ⧸
        K28IntegralKernelObstruction.fullMatrixRelations) * d.natAbs ≤ n * d.natAbs := by
      simpa only [Nat.mul_comm] using hup
    exact Nat.le_of_mul_le_mul_right hup' hdpos
  · exact Nat.le_of_dvd hpos hn


#print sig natCard_fullMatrixRelations_eq_of_primitive_row_dvd_coefficient
#print axioms natCard_fullMatrixRelations_eq_of_primitive_row_dvd_coefficient
#print sig GenericCyclicIndex.addOrderOf_mk_of_cofactorKernelCertificate
#print axioms relIndex_sup_zmultiples_eq_natAbs
#print axioms selected_relIndex_sup_zmultiples
#print axioms GenericCyclicIndex.addOrderOf_mk_of_cofactorKernelCertificate
assert_axioms_only relIndex_sup_zmultiples_eq_natAbs
  selected_relIndex_sup_zmultiples
  GenericCyclicIndex.addOrderOf_mk_of_cofactorKernelCertificate
  GenericCyclicIndex.addOrderOf_mk_of_row_eq_smul_of_primitiveAlong
  GenericCyclicIndex.addOrderOf_mk_eq_natAbs_of_hasExactIntegerKernel
  natCard_fullMatrixRelations_eq_of_primitive_row_dvd_coefficient

end Elkies28.K28CyclicIndex
