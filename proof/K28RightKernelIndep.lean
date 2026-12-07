import K28RightKernelCore

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

namespace Elkies28.K28TwoLocal

/-- In particular the twenty columns are right-kernel vectors over F2. -/
theorem Amod_mul_Nmod_eq_zero : Amod * Nmod = 0 := by
  have h := congrArg (fun M : Matrix (Fin 149155) (Fin 20) ℤ =>
    M.map (Int.castRingHom (ZMod 2))) fullData_mul_retainedN_eq_two_mul_ANHalf
  rw [Matrix.map_mul] at h
  have hr : ((2 : ℤ) • ANHalf).map (Int.castRingHom (ZMod 2)) = 0 := by
    ext r t
    simp [Matrix.smul_apply]
    left
    decide
  rwa [hr] at h

/-- The free retained coordinates literally form an identity minor over F2. -/
theorem free_minor_mod : Nmod.submatrix freeCols id = 1 := by decide +kernel

/-- The right-kernel candidates have independent columns over F2. -/
theorem Nmod_mulVec_injective : Function.Injective Nmod.mulVecLin := by
  have hk : LinearMap.ker Nmod.mulVecLin = ⊥ := by
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    funext i
    calc
      v i = ((1 : Matrix (Fin 20) (Fin 20) (ZMod 2)).mulVec v) i := by simp
      _ = ((Nmod.submatrix freeCols id).mulVecLin v) i := by rw [free_minor_mod]; rfl
      _ = (Nmod.mulVecLin v) (freeCols i) := by rfl
      _ = 0 := congrFun hv (freeCols i)
  exact LinearMap.ker_eq_bot.mp hk


#print sig Amod_mul_Nmod_eq_zero
#print sig free_minor_mod
#print sig Nmod_mulVec_injective
#print axioms Amod_mul_Nmod_eq_zero
#print axioms free_minor_mod
#print axioms Nmod_mulVec_injective

end Elkies28.K28TwoLocal
