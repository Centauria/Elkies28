import ClassRankMatrix

set_option maxRecDepth 100000

/-!
# Exact small-dual certificate and the localized-class obstruction

This module does not prove any class-group generation statement and does not use
GRH. It proves the literal 17 by 20 small-dual matrix has rank five, and the
resulting exact quotient-dimension obstruction when the actual small-localized
quotient is 15-dimensional. Number-field completeness and ideal identities are
outside this module and must be supplied separately.
-/

namespace Elkies28.LocalizedClassNoGo

/-- The literal entries of `small_dual_matrix_rows` from PartialLocalization.json. -/
def smallDual : Matrix (Fin 17) (Fin 20) (ZMod 2) := Matrix.of
  ![![0,1,1,0,0,0,1,1,1,1,0,1,1,1,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,1,1,0,1,1,0,1,1,1,1,1,1,1,0,0,1],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,1,1,0,1,1,0,1,1,1,1,1,1,1,0,0,1],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,1,0,1,1,0,0,1,1,0,0,1,0,0,1,0,1,1],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,1,0,1,0,1,1,0,0,1,0,0,0,0,1,0,0,0,0],
    ![1,1,1,1,1,1,1,0,1,0,1,0,1,1,0,1,1,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

/-- Five row patterns, selecting the repeated row only once. -/
def keptRows : Fin 5 → Fin 17 := ![0, 5, 11, 14, 15]

/-- A five-column minor, with pivot columns `0,1,3,4,8`. -/
def keptCols : Fin 5 → Fin 20 := ![0, 1, 3, 4, 8]

/-- The selected 5 by 5 minor has determinant one, checked by kernel
reduction with `decide`. -/
theorem keptMinor_det : (smallDual.submatrix keptRows keptCols).det = 1 := by
  decide

/-- The selected minor gives the lower bound five on the rank. -/
theorem five_le_smallDual_rank : 5 ≤ smallDual.rank := by
  have hdet : (smallDual.submatrix keptRows keptCols).det ≠ 0 := by
    rw [keptMinor_det]
    exact one_ne_zero
  have hrank := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin] at hrank
  rw [← hrank]
  exact Matrix.rank_submatrix_le smallDual keptRows keptCols

/-- A selector expressing every row as zero or one of the five kept rows. -/
def rowSelector : Matrix (Fin 17) (Fin 5) (ZMod 2) := Matrix.of
  ![![1,0,0,0,0],
    ![0,0,0,0,0], ![0,0,0,0,0], ![0,0,0,0,0], ![0,0,0,0,0],
    ![0,1,0,0,0],
    ![0,0,0,0,0],
    ![0,1,0,0,0],
    ![0,0,0,0,0], ![0,0,0,0,0], ![0,0,0,0,0],
    ![0,0,1,0,0],
    ![0,0,0,0,0], ![0,0,0,0,0],
    ![0,0,0,1,0],
    ![0,0,0,0,1],
    ![0,0,0,0,0]]

/-- Exact row-repetition certificate. -/
theorem smallDual_factorization :
    smallDual = rowSelector * smallDual.submatrix keptRows id := by
  decide

/-- Exact rank of the small-dual payload. -/
theorem smallDual_rank : smallDual.rank = 5 := by
  apply le_antisymm
  · rw [smallDual_factorization]
    exact (Matrix.rank_mul_le_left _ _).trans (by
      simpa using Matrix.rank_le_card_width rowSelector)
  · exact five_le_smallDual_rank

/-- Right-nullity of the small dual is 15. -/
theorem smallDual_kernel_finrank :
    Module.finrank (ZMod 2) (LinearMap.ker smallDual.mulVecLin) = 15 := by
  have h := LinearMap.finrank_range_add_finrank_ker smallDual.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change smallDual.rank + Module.finrank (ZMod 2) (LinearMap.ker smallDual.mulVecLin) = 20
    at h
  rw [smallDual_rank] at h
  omega

/-- The restriction row space in the dual-coordinate model. -/
def smallKilled : Submodule (ZMod 2) (Fin 20 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range smallDual.row)

/-- The restriction row space has dimension five in this model. -/
theorem smallKilled_finrank : Module.finrank (ZMod 2) smallKilled = 5 := by
  rw [smallKilled, ← Matrix.rank_eq_finrank_span_row, smallDual_rank]

/-- The numeric quotient coordinate model has dimension 15. -/
theorem smallModel_finrank :
    Module.finrank (ZMod 2) ((Fin 20 → ZMod 2) ⧸ smallKilled) = 15 := by
  have hq := smallKilled.finrank_quotient_add_finrank (R := ZMod 2)
  rw [smallKilled_finrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hq
  omega

/-- The subspace killed on the final localization step. -/
def ramifiedSpan {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x y z : V) : Submodule (ZMod 2) V :=
  Submodule.span (ZMod 2) {x, y, z}

/-- Over `F_2`, `x+y+z=0` makes the third generator redundant. -/
theorem ramifiedSpan_eq_span_pair {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x y z : V) (h : x + y + z = 0) :
    ramifiedSpan x y z = Submodule.span (ZMod 2) {x, y} := by
  have hzneg : z = -(x + y) := eq_neg_of_add_eq_zero_right h
  have hz : z = x + y := by
    simpa only [neg_add, ZModModule.neg_eq_self] using hzneg
  apply le_antisymm
  · rw [ramifiedSpan, Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · rw [hz]
      exact (Submodule.span (ZMod 2) {x, y}).add_mem
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)

/-- The three ramified classes cut at most two actual dimensions. -/
theorem finrank_ramifiedSpan_le_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x y z : V) (h : x + y + z = 0) :
    Module.finrank (ZMod 2) (ramifiedSpan x y z) ≤ 2 := by
  classical
  rw [ramifiedSpan_eq_span_pair x y z h]
  exact (finrank_span_le_card {x, y}).trans (by
    simpa using (Finset.card_le_two : ({x, y} : Finset V).card ≤ 2))

/-- Exact quotient formula under the derivative relation. -/
theorem finrank_quotient_ramifiedSpan {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (x y z : V) (_h : x + y + z = 0) :
    Module.finrank (ZMod 2) (V ⧸ ramifiedSpan x y z) =
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) (ramifiedSpan x y z) :=
  Submodule.finrank_quotient _

/-- A 15-dimensional small-localized quotient leaves dimension at least 13. -/
theorem thirteen_le_finrank_quotient_ramifiedSpan
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (hV : Module.finrank (ZMod 2) V = 15) (x y z : V) (h : x + y + z = 0) :
    13 ≤ Module.finrank (ZMod 2) (V ⧸ ramifiedSpan x y z) := by
  have hq := (ramifiedSpan x y z).finrank_quotient_add_finrank (R := ZMod 2)
  have hle := finrank_ramifiedSpan_le_two x y z h
  rw [hV] at hq
  omega

/-- Explicit 15-dimensional model: every further quotient satisfying the
three-class derivative relation has dimension at least 13. -/
theorem thirteen_le_smallModel_quotient
    (x y z : (Fin 20 → ZMod 2) ⧸ smallKilled) (h : x + y + z = 0) :
    13 ≤ Module.finrank (ZMod 2)
      (((Fin 20 → ZMod 2) ⧸ smallKilled) ⧸ ramifiedSpan x y z) :=
  thirteen_le_finrank_quotient_ramifiedSpan smallModel_finrank x y z h

/-- Hence `g_S ≤ 12` cannot follow in this exact 15-dimensional situation. -/
theorem not_finrank_quotient_ramifiedSpan_le_twelve
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (hV : Module.finrank (ZMod 2) V = 15) (x y z : V) (h : x + y + z = 0) :
    ¬ Module.finrank (ZMod 2) (V ⧸ ramifiedSpan x y z) ≤ 12 := by
  have h13 := thirteen_le_finrank_quotient_ramifiedSpan hV x y z h
  omega

end Elkies28.LocalizedClassNoGo

#print axioms Elkies28.LocalizedClassNoGo.keptMinor_det
#print axioms Elkies28.LocalizedClassNoGo.smallDual_rank
#print axioms Elkies28.LocalizedClassNoGo.smallDual_kernel_finrank
#print axioms Elkies28.LocalizedClassNoGo.smallKilled_finrank
#print axioms Elkies28.LocalizedClassNoGo.smallModel_finrank
#print axioms Elkies28.LocalizedClassNoGo.finrank_ramifiedSpan_le_two
#print axioms Elkies28.LocalizedClassNoGo.finrank_quotient_ramifiedSpan
#print axioms Elkies28.LocalizedClassNoGo.thirteen_le_finrank_quotient_ramifiedSpan
#print axioms Elkies28.LocalizedClassNoGo.thirteen_le_smallModel_quotient
#print axioms Elkies28.LocalizedClassNoGo.not_finrank_quotient_ramifiedSpan_le_twelve
