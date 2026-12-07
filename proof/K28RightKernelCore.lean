import K28TwoLocalRetained

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

namespace Elkies28.K28TwoLocal
open Elkies28.PackedCSR

/-- Actual retained integer matrix of twenty binary right-kernel candidates. -/
def retainedN : Matrix (Fin 92638) (Fin 20) ℤ :=
  fun j t => retainedKernelEntry t j

/-- Exact integral halves of A*N, with zero-based raw rows. -/
def ANHalf : Matrix (Fin 149155) (Fin 20) ℤ :=
  fun r t => rawHalfDot (FullData.rowCode r.val) (kernelBits t)

/-- The twenty free retained columns are an identity minor of N. -/
def freeCols : Fin 20 → Fin 92638 := ![
  ⟨92613, by decide⟩, ⟨92614, by decide⟩, ⟨92615, by decide⟩, ⟨92616, by decide⟩,
  ⟨92617, by decide⟩, ⟨92618, by decide⟩, ⟨92619, by decide⟩, ⟨92621, by decide⟩,
  ⟨92622, by decide⟩, ⟨92623, by decide⟩, ⟨92624, by decide⟩, ⟨92625, by decide⟩,
  ⟨92627, by decide⟩, ⟨92628, by decide⟩, ⟨92630, by decide⟩, ⟨92631, by decide⟩,
  ⟨92633, by decide⟩, ⟨92634, by decide⟩, ⟨92636, by decide⟩, ⟨92637, by decide⟩]

/- Right-kernel exactness does not need the odd-minor selection function. -/
/-- The actual retained integral presentation matrix. -/
abbrev Amod : Matrix (Fin 149155) (Fin 92638) (ZMod 2) :=
  FullData.A.map (Int.castRingHom (ZMod 2))

/-- The same binary candidates in F2. -/
abbrev Nmod : Matrix (Fin 92638) (Fin 20) (ZMod 2) :=
  retainedN.map (Int.castRingHom (ZMod 2))

/-- Exact integral matrix relation A*N = 2*(AN/2). -/
theorem fullData_mul_retainedN_eq_two_mul_ANHalf :
    FullData.A * retainedN = (2 : ℤ) • ANHalf := by
  ext r t
  change (∑ j : Fin 92638, FullData.A r j * retainedKernelEntry t j) =
    2 * rawHalfDot (FullData.rowCode r.val) (kernelBits t)
  exact fullData_AN_entry_eq_two_mul_half r t

#print sig fullData_mul_retainedN_eq_two_mul_ANHalf
#print axioms fullData_mul_retainedN_eq_two_mul_ANHalf

end Elkies28.K28TwoLocal
