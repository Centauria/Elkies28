import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import K28Audit.AxiomCheck

/-! # Determinant invariance for finite row-addition tapes

This is a small generic component for a future selected-matrix certificate.  It
contains no literal K28 matrix data and proves no selected-minor or global-index
statement.

`SparseUnitReduce.cpp` performs `Rᵢ ← Rᵢ - factor • Rₚ`, with `i ≠ p`.
The coefficient stored in `RowAdd` is the `a` in `R_dst ← R_dst + a • R_src`;
`sparseUnitReduceStep` therefore stores `-factor`, not `factor`.  The engine
has no physical row swap or row scaling operation.  Its separate pivot-unit
and active-label cofactor signs concern row/column deletion and are outside
this finite-tape component.
-/
namespace Elkies28.K28ModularUnitStep

open scoped Matrix

universe u v

/-- A valid elementary row addition `R_dst ← R_dst + coeff • R_src`. -/
structure RowAdd (n : Type u) (R : Type v) where
  dst : n
  src : n
  coeff : R
  dst_ne_src : dst ≠ src

namespace RowAdd

variable {n : Type u} {R : Type v} [CommRing R] [Fintype n] [DecidableEq n]

/-- Apply one row addition, changing only the destination row. -/
def apply (op : RowAdd n R) (A : Matrix n n R) : Matrix n n R :=
  A.updateRow op.dst (A op.dst + op.coeff • A op.src)

/-- One row addition preserves the determinant over any commutative ring,
in particular over any field. -/
@[simp] theorem det_apply (op : RowAdd n R) (A : Matrix n n R) :
    (op.apply A).det = A.det :=
  Matrix.det_updateRow_add_smul_self A op.dst_ne_src op.coeff

/-- Replay a finite tape in list order: the head operation is applied first. -/
def run : List (RowAdd n R) → Matrix n n R → Matrix n n R
  | [], A => A
  | op :: tape, A => run tape (op.apply A)

/-- Every finite valid row-addition tape preserves the determinant. -/
@[simp] theorem det_run (tape : List (RowAdd n R)) (A : Matrix n n R) :
    (run tape A).det = A.det := by
  induction tape generalizing A with
  | nil => rfl
  | cons op tape ih =>
      change (run tape (op.apply A)).det = A.det
      exact (ih (op.apply A)).trans (det_apply op A)

end RowAdd

variable {n : Type u} {R : Type v} [CommRing R] [Fintype n] [DecidableEq n]

/-- The exact row operation used by `SparseUnitReduce.cpp`:
`R_dst ← R_dst - factor • R_src`. -/
def sparseUnitReduceStep (A : Matrix n n R) (dst src : n) (factor : R)
    (h : dst ≠ src) : Matrix n n R :=
  (RowAdd.mk dst src (-factor) h).apply A

omit [Fintype n] in
theorem sparseUnitReduceStep_eq_updateRow (A : Matrix n n R) (dst src : n)
    (factor : R) (h : dst ≠ src) :
    sparseUnitReduceStep A dst src factor h =
      A.updateRow dst (A dst - factor • A src) := by
  simp [sparseUnitReduceStep, RowAdd.apply, sub_eq_add_neg]

@[simp] theorem det_sparseUnitReduceStep (A : Matrix n n R) (dst src : n)
    (factor : R) (h : dst ≠ src) :
    (sparseUnitReduceStep A dst src factor h).det = A.det :=
  RowAdd.det_apply _ A

namespace Examples

/-- A non-diagonal `2 × 2` test matrix over the field `ZMod 5`. -/
def matrix2 : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  !![1, 2; 3, 4]

/-- Two nontrivial row additions in chronological order. -/
def tape2 : List (RowAdd (Fin 2) (ZMod 5)) :=
  [⟨0, 1, 2, by decide⟩, ⟨1, 0, -1, by decide⟩]

/-- Kernel computation of the actual replayed matrix, not merely of its det. -/
theorem run_tape2 : RowAdd.run tape2 matrix2 = !![2, 0; 1, 4] := by
  decide +kernel

/-- The original and replayed determinants are both `3` in `ZMod 5`. -/
theorem det_tape2 : (RowAdd.run tape2 matrix2).det = 3 := by
  rw [RowAdd.det_run]
  norm_num [matrix2, Matrix.det_fin_two_of]
  decide +kernel

/-- A nontrivial `3 × 3` test matrix over the field `ZMod 7`. -/
def matrix3 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  !![1, 2, 0; 0, 1, 3; 2, 0, 1]

/-- A two-operation tape using both a positive and a negative coefficient. -/
def tape3 : List (RowAdd (Fin 3) (ZMod 7)) :=
  [⟨0, 1, 2, by decide⟩, ⟨2, 0, -1, by decide⟩]

/-- Kernel computation of the replayed `3 × 3` matrix. -/
theorem run_tape3 :
    RowAdd.run tape3 matrix3 = !![1, 4, 6; 0, 1, 3; 1, 3, 2] := by
  decide +kernel

/-- The original and replayed determinants are both `6` in `ZMod 7`. -/
theorem det_tape3 : (RowAdd.run tape3 matrix3).det = 6 := by
  rw [RowAdd.det_run]
  norm_num [matrix3, Matrix.det_fin_three]
  decide +kernel

end Examples

#print sig RowAdd.det_apply
#print sig RowAdd.det_run
#print sig sparseUnitReduceStep_eq_updateRow
#print sig det_sparseUnitReduceStep
#print sig Examples.run_tape2
#print sig Examples.det_tape2
#print sig Examples.run_tape3
#print sig Examples.det_tape3

#print axioms RowAdd.det_apply
#print axioms RowAdd.det_run
#print axioms sparseUnitReduceStep_eq_updateRow
#print axioms det_sparseUnitReduceStep
#print axioms Examples.run_tape2
#print axioms Examples.det_tape2
#print axioms Examples.run_tape3
#print axioms Examples.det_tape3

assert_axioms_only RowAdd.det_apply RowAdd.det_run
  sparseUnitReduceStep_eq_updateRow det_sparseUnitReduceStep
  Examples.run_tape2 Examples.det_tape2 Examples.run_tape3 Examples.det_tape3

end Elkies28.K28ModularUnitStep
