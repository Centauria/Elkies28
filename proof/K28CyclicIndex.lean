import K28RowCyclicSaturation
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
#print sig selected_relIndex_sup_zmultiples
#print sig GenericCyclicIndex.addOrderOf_mk_of_cofactorKernelCertificate
#print axioms relIndex_sup_zmultiples_eq_natAbs
#print axioms selected_relIndex_sup_zmultiples
#print axioms GenericCyclicIndex.addOrderOf_mk_of_cofactorKernelCertificate
assert_axioms_only relIndex_sup_zmultiples_eq_natAbs
  selected_relIndex_sup_zmultiples
  GenericCyclicIndex.addOrderOf_mk_of_cofactorKernelCertificate
  GenericCyclicIndex.addOrderOf_mk_of_row_eq_smul_of_primitiveAlong
  GenericCyclicIndex.addOrderOf_mk_eq_natAbs_of_hasExactIntegerKernel

end Elkies28.K28CyclicIndex
