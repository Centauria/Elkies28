import K28RightKernelCore
import K28Audit.AxiomCheck

/-!
# Five independent restrictions on the actual Nmod coefficients

This module is deliberately separate from prime/ideal-class semantics.  All
coordinates are retained indices of `Nmod`; the literal bit matrix is compared
with the actual `FullData.keep`, not with an independently guessed projection.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option Elab.async false

namespace Elkies28.K28SmallFiveCertificate
open Elkies28.K28TwoLocal

/-- Five actual retained coordinates, in zero-based order. -/
def coord : Fin 5 → Fin 92638 := ![0, 5, 11, 14, 4899]

/-- The restriction at these five coordinates of the twenty-dimensional
candidate right-kernel coefficients. -/
def fiveRestriction : Matrix (Fin 5) (Fin 20) (ZMod 2) :=
  Nmod.submatrix coord id

/-- Pivot columns for a verifying minor. -/
def minorCols : Fin 5 → Fin 20 := ![0, 1, 3, 4, 8]

/-- Compact arithmetic certificate generated from `K28TwoLocalData`, then
confirmed against the actual retained matrix by the Lean kernel term below. -/
def explicitFiveN : Matrix (Fin 5) (Fin 20) (ZMod 2) := Matrix.of ![
  ![0,1,1,0,0,0,1,1,1,1,0,1,1,1,0,0,0,0,0,0],
  ![0,0,0,1,1,1,0,1,1,0,1,1,1,1,1,1,1,0,0,1],
  ![0,1,1,1,0,1,1,0,0,1,1,0,0,1,0,0,1,0,1,1],
  ![0,1,1,0,1,0,1,1,0,0,1,0,0,0,0,1,0,0,0,0],
  ![1,1,1,1,1,1,1,0,1,0,1,0,1,1,0,1,1,0,0,0]]

 theorem fiveRestriction_eq_literal : fiveRestriction = explicitFiveN := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

 theorem fiveMinor_det_one :
    (fiveRestriction.submatrix id minorCols).det = 1 := by
  rw [fiveRestriction_eq_literal]
  decide +kernel

/-- These rows give at least five independent restrictions on Nmod
coefficients.  This is ordinary linear algebra, not independence of ordinary
ideal classes or a generation assertion. -/
theorem five_le_rank_fiveRestriction : 5 ≤ Module.finrank (ZMod 2)
    (LinearMap.range fiveRestriction.mulVecLin) := by
  have hdet : (fiveRestriction.submatrix id minorCols).det ≠ 0 := by
    rw [fiveMinor_det_one]
    exact one_ne_zero
  have hrank := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin] at hrank
  change 5 ≤ fiveRestriction.rank
  calc
    5 = (fiveRestriction.submatrix id minorCols).rank := hrank.symm
    _ ≤ fiveRestriction.rank := Matrix.rank_submatrix_le fiveRestriction id minorCols

#print sig fiveRestriction_eq_literal
#print sig fiveMinor_det_one
#print sig five_le_rank_fiveRestriction
assert_axioms_only fiveRestriction_eq_literal
assert_axioms_only fiveMinor_det_one
assert_axioms_only five_le_rank_fiveRestriction
end Elkies28.K28SmallFiveCertificate
