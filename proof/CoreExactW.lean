import CoreLocalization
import ClassRankMatrix

open Elkies28 IsDedekindDomain

namespace Elkies28.CoreExact

noncomputable section

variable {C D : Type*} [AddCommGroup C] [AddCommGroup D]

/-- The map between square-class quotients induced by an additive homomorphism. -/
def inducedMap (e : C →+ D) :
    (C ⧸ (TwoRankQuotient.twoMap C).range) →+
      (D ⧸ (TwoRankQuotient.twoMap D).range) :=
  QuotientAddGroup.map _ _ e (by
    rintro _ ⟨x, rfl⟩
    change e ((2 : ℕ) • x) ∈ (TwoRankQuotient.twoMap D).range
    rw [map_nsmul]
    exact ⟨e x, rfl⟩)

lemma inducedMap_apply (e : C →+ D) (x : C) :
    inducedMap e (ClassRankMatrix.modTwoQuot C x) = ClassRankMatrix.modTwoQuot D (e x) := rfl

/-- Over `ZMod 2`, additive closure and linear span have the same elements. -/
lemma closure_eq_span_toAddSubgroup {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (G : Set V) : AddSubgroup.closure G = (Submodule.span (ZMod 2) G).toAddSubgroup := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro x hx
    exact Submodule.subset_span hx
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact AddSubgroup.subset_closure hx
    | zero => exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy => exact AddSubgroup.add_mem _ hx hy
    | smul a x _ hx =>
        fin_cases a
        · change (0 : ZMod 2) • x ∈ AddSubgroup.closure G
          rw [zero_smul]
          exact AddSubgroup.zero_mem _
        · change (1 : ZMod 2) • x ∈ AddSubgroup.closure G
          rw [one_smul]
          exact hx

/-- Exact kernel on square classes from an exact additive kernel and surjectivity. -/
theorem ker_inducedMap (e : C →+ D) (he : Function.Surjective e) (G : Set C)
    (hker : e.ker = AddSubgroup.closure G) :
    (inducedMap e).ker = AddSubgroup.closure (ClassRankMatrix.modTwoQuot C '' G) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (TwoRankQuotient.twoMap C).range x
    have hxD : ClassRankMatrix.modTwoQuot D (e x) = 0 := by
      change inducedMap e (ClassRankMatrix.modTwoQuot C x) = 0 at hx
      simpa only [inducedMap_apply] using hx
    have hex : e x ∈ (TwoRankQuotient.twoMap D).range := by
      have hxD' : e x ∈ (ClassRankMatrix.modTwoQuot D).ker := hxD
      rwa [ClassRankMatrix.modTwoQuot, QuotientAddGroup.ker_mk'] at hxD'
    obtain ⟨y, hy⟩ := hex
    obtain ⟨z, rfl⟩ := he y
    change (2 : ℕ) • e z = e x at hy
    have hwker : x - (2 : ℕ) • z ∈ e.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, ← hy, sub_self]
    have hw : x - (2 : ℕ) • z ∈ AddSubgroup.closure G := by
      rw [← hker]
      exact hwker
    have hqw := AddSubgroup.mem_map_of_mem (ClassRankMatrix.modTwoQuot C) hw
    rw [AddMonoidHom.map_closure] at hqw
    have hq2 : ClassRankMatrix.modTwoQuot C ((2 : ℕ) • z) = 0 := by
      rw [ClassRankMatrix.modTwoQuot_apply, ← AddMonoidHom.mem_ker,
        QuotientAddGroup.ker_mk']
      exact ⟨z, rfl⟩
    have hqeq : ClassRankMatrix.modTwoQuot C (x - (2 : ℕ) • z) =
        ClassRankMatrix.modTwoQuot C x := by
      rw [map_sub, hq2, sub_zero]
    rw [hqeq] at hqw
    exact hqw
  · rw [AddSubgroup.closure_le]
    rintro x ⟨y, hy, rfl⟩
    change inducedMap e (ClassRankMatrix.modTwoQuot C y) = 0
    rw [inducedMap_apply]
    have hyker : y ∈ e.ker := by
      rw [hker]
      exact AddSubgroup.subset_closure hy
    rw [AddMonoidHom.mem_ker] at hyker
    rw [hyker, map_zero]

/-- The same exact kernel in the `LinearMap.ker`/`Submodule.span` form used downstream. -/
theorem ker_inducedMap_linear (e : C →+ D) (he : Function.Surjective e) (G : Set C)
    (hker : e.ker = AddSubgroup.closure G) :
    LinearMap.ker ((inducedMap e).toZModLinearMap 2) =
      Submodule.span (ZMod 2) (ClassRankMatrix.modTwoQuot C '' G) := by
  apply Submodule.ext
  intro x
  change x ∈ (inducedMap e).ker ↔ x ∈ (Submodule.span (ZMod 2)
    (ClassRankMatrix.modTwoQuot C '' G)).toAddSubgroup
  rw [ker_inducedMap e he G hker, closure_eq_span_toAddSubgroup]

/-- In the quotient modulo doubles, `2r + u = 0` forces `u` to vanish. -/
theorem modTwoQuot_eq_zero_of_two_nsmul_add_eq_zero (r u : C)
    (h : (2 : ℕ) • r + u = 0) : ClassRankMatrix.modTwoQuot C u = 0 := by
  have hq : (2 : ℕ) • ClassRankMatrix.modTwoQuot C r + ClassRankMatrix.modTwoQuot C u = 0 := by
    rw [← map_nsmul, ← map_add, h, map_zero]
  have hdouble : (2 : ℕ) • ClassRankMatrix.modTwoQuot C r = 0 := by
    rw [← map_nsmul]
    have hmem : (2 : ℕ) • r ∈ (ClassRankMatrix.modTwoQuot C).ker := by
      change ClassRankMatrix.modTwoQuot C ((2 : ℕ) • r) = 0
      rw [ClassRankMatrix.modTwoQuot_apply, ← AddMonoidHom.mem_ker,
        QuotientAddGroup.ker_mk']
      exact ⟨r, rfl⟩
    exact hmem
  rw [hdouble, zero_add] at hq
  exact hq

#print axioms Elkies28.CoreExact.ker_inducedMap
#print axioms Elkies28.CoreExact.ker_inducedMap_linear
#print axioms Elkies28.CoreExact.modTwoQuot_eq_zero_of_two_nsmul_add_eq_zero

end
end Elkies28.CoreExact
