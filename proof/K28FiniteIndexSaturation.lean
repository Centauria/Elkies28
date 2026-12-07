import K28OrdinarySemanticCompat

/-!
# A finite-index saturation criterion for integral kernel exactness

This module proves an alternative to the ordinary class-cardinality criterion.
Let `R` be the literal retained raw-row relation lattice.  If every integral
kernel vector has an explicit decomposition `r + 2 • z` with `r ∈ R`, and all
the doubled coordinate basis vectors belong to `R`, then `R` is exactly the
integral kernel.  No integral-surjectivity or class-number premise is used.

The two certificate inputs are not supplied for K28 here.  In particular,
mod-two nullity `20` does not supply either one.  The second input implies the
raw quotient has exponent dividing two, and is the property that distinguishes
an elementary-two presentation from the existing `[4]` versus `[2]` example.
-/

open NumberField

namespace Elkies28.K28FiniteIndexSaturation

noncomputable section
open scoped BigOperators

/-- A coordinatewise certificate that doubling kills the presented quotient.
It is enough to check doubled coordinate basis vectors. -/
lemma two_nsmul_mem_of_pi_single
    {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Submodule ℤ (ι → ℤ))
    (h : ∀ j, (2 : ℕ) • Pi.single j (1 : ℤ) ∈ R) (x : ι → ℤ) :
    (2 : ℕ) • x ∈ R := by
  classical
  have hx : (2 : ℕ) • x =
      ∑ j : ι, x j • ((2 : ℕ) • Pi.single j (1 : ℤ)) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  rw [hx]
  exact R.sum_mem fun j _ => R.toAddSubgroup.zsmul_mem (h j) (x j)

/-- Every vector in the literal mod-two raw-row span has an integral lift in
the literal raw-row lattice.  Scalar coefficients are lifted by `ZMod.val`. -/
lemma exists_integral_relation_rawRowModTwoHom_eq
    {y : Fin 92638 → ZMod 2}
    (hy : y ∈ Elkies28.K28OrdinarySemanticCompat.fullDataModTwoRelations) :
    ∃ r ∈ Elkies28.K28IntegralKernelObstruction.fullMatrixRelations,
      Elkies28.K28OrdinarySemanticCompat.rawRowModTwoHom r = y := by
  unfold Elkies28.K28OrdinarySemanticCompat.fullDataModTwoRelations at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨FullData.A i, ?_, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨r, hr, rfl⟩ := ihx
      obtain ⟨s, hs, rfl⟩ := ihy
      exact ⟨r + s, add_mem hr hs, map_add _ _ _⟩
  | smul a x hx ih =>
      obtain ⟨r, hr, rfl⟩ := ih
      refine ⟨(a.val : ℤ) • r,
        Elkies28.K28IntegralKernelObstruction.fullMatrixRelations.toAddSubgroup.zsmul_mem
          hr (a.val : ℤ), ?_⟩
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod 2) (a.val : ℤ),
        Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Unpack a literal mod-two raw relation as an integral raw relation plus a
pointwise doubled vector. -/
lemma exists_raw_relation_add_two_nsmul_of_mem_modTwoRelations
    {x : Fin 92638 → ℤ}
    (hx : Elkies28.K28OrdinarySemanticCompat.rawRowModTwoHom x ∈
      Elkies28.K28OrdinarySemanticCompat.fullDataModTwoRelations) :
    ∃ r ∈ Elkies28.K28IntegralKernelObstruction.fullMatrixRelations,
      ∃ z, x = r + (2 : ℕ) • z := by
  obtain ⟨r, hr, hrr⟩ := exists_integral_relation_rawRowModTwoHom_eq hx
  have heven : ∀ j, Even ((x - r) j) := by
    intro j
    apply ZMod.intCast_eq_zero_iff_even.mp
    simp only [Pi.sub_apply, Int.cast_sub]
    exact sub_eq_zero.mpr (congrFun hrr j).symm
  choose z hz using heven
  refine ⟨r, hr, z, ?_⟩
  have hd : x - r = z + z := by
    funext j
    exact hz j
  calc
    x = r + (x - r) := by abel
    _ = r + (z + z) := by rw [hd]
    _ = r + (2 : ℕ) • z := by abel

/-- **Finite-index saturation criterion on the actual K28 ordinary map.**

The first input is an explicit lift of the required mod-two kernel statement:
an integral kernel vector is a raw relation plus a doubled vector.  The second
input is the finite-index two-saturation certificate.  Together they prove
literal integral kernel equality without knowing the true class number. -/
theorem actual_kernel_eq_of_modTwo_decomposition_of_doubled_basis
    (hrows : ∀ i, Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hmod : ∀ x, Elkies28.K28OrdinaryPresentation.ordinaryPi x = 0 →
      ∃ r ∈ Elkies28.K28IntegralKernelObstruction.fullMatrixRelations,
        ∃ z, x = r + (2 : ℕ) • z)
    (htwo : ∀ j : Fin 92638,
      (2 : ℕ) • Pi.single j (1 : ℤ) ∈
        Elkies28.K28IntegralKernelObstruction.fullMatrixRelations) :
    Elkies28.K28IntegralKernelObstruction.fullMatrixRelations =
      LinearMap.ker Elkies28.K28OrdinaryPresentation.ordinaryPi := by
  apply le_antisymm
  · rw [Elkies28.K28IntegralKernelObstruction.fullMatrixRelations, Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact hrows i
  · intro x hx
    obtain ⟨r, hr, z, rfl⟩ := hmod x hx
    exact add_mem hr
      (two_nsmul_mem_of_pi_single
        Elkies28.K28IntegralKernelObstruction.fullMatrixRelations htwo z)

/-- The same criterion with doubling checked directly on all vectors, avoiding
any expansion of the coordinate basis in a caller. -/
theorem actual_kernel_eq_of_modTwo_decomposition_of_doubling
    (hrows : ∀ i, Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hmod : ∀ x, Elkies28.K28OrdinaryPresentation.ordinaryPi x = 0 →
      ∃ r ∈ Elkies28.K28IntegralKernelObstruction.fullMatrixRelations,
        ∃ z, x = r + (2 : ℕ) • z)
    (htwo : ∀ z, (2 : ℕ) • z ∈
      Elkies28.K28IntegralKernelObstruction.fullMatrixRelations) :
    Elkies28.K28IntegralKernelObstruction.fullMatrixRelations =
      LinearMap.ker Elkies28.K28OrdinaryPresentation.ordinaryPi := by
  apply le_antisymm
  · rw [Elkies28.K28IntegralKernelObstruction.fullMatrixRelations, Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact hrows i
  · intro x hx
    obtain ⟨r, hr, z, rfl⟩ := hmod x hx
    exact add_mem hr (htwo z)

/-- Direct literal-`F2` form of the criterion.  Every actual integral kernel
vector whose reduction lies in the existing `fullDataModTwoRelations` is
automatically decomposed by the preceding lifting lemma. -/
theorem actual_kernel_eq_of_modTwoRelations_of_doubled_basis
    (hrows : ∀ i, Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hmod : ∀ x, Elkies28.K28OrdinaryPresentation.ordinaryPi x = 0 →
      Elkies28.K28OrdinarySemanticCompat.rawRowModTwoHom x ∈
        Elkies28.K28OrdinarySemanticCompat.fullDataModTwoRelations)
    (htwo : ∀ j : Fin 92638,
      (2 : ℕ) • Pi.single j (1 : ℤ) ∈
        Elkies28.K28IntegralKernelObstruction.fullMatrixRelations) :
    Elkies28.K28IntegralKernelObstruction.fullMatrixRelations =
      LinearMap.ker Elkies28.K28OrdinaryPresentation.ordinaryPi := by
  apply actual_kernel_eq_of_modTwo_decomposition_of_doubled_basis hrows _ htwo
  intro x hx
  exact exists_raw_relation_add_two_nsmul_of_mem_modTwoRelations (hmod x hx)

#print sig two_nsmul_mem_of_pi_single
#print sig exists_integral_relation_rawRowModTwoHom_eq
#print sig exists_raw_relation_add_two_nsmul_of_mem_modTwoRelations
#print sig actual_kernel_eq_of_modTwo_decomposition_of_doubled_basis
#print sig actual_kernel_eq_of_modTwo_decomposition_of_doubling
#print sig actual_kernel_eq_of_modTwoRelations_of_doubled_basis
#print axioms two_nsmul_mem_of_pi_single
#print axioms exists_integral_relation_rawRowModTwoHom_eq
#print axioms exists_raw_relation_add_two_nsmul_of_mem_modTwoRelations
#print axioms actual_kernel_eq_of_modTwo_decomposition_of_doubled_basis
#print axioms actual_kernel_eq_of_modTwo_decomposition_of_doubling
#print axioms actual_kernel_eq_of_modTwoRelations_of_doubled_basis

end
end Elkies28.K28FiniteIndexSaturation
