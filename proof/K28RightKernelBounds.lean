import K28RightKernelIndep

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

namespace Elkies28.K28TwoLocal

/-- The candidate columns have rank exactly twenty. -/
theorem Nrange_finrank : Module.finrank (ZMod 2) (LinearMap.range Nmod.mulVecLin) = 20 := by
  rw [LinearMap.finrank_range_of_inj (f := Nmod.mulVecLin) Nmod_mulVec_injective]
  exact (Module.finrank_fintype_fun_eq_card (ZMod 2) (η := Fin 20)).trans (Fintype.card_fin 20)

/-- The candidate column span is included in the literal right kernel. -/
theorem Nrange_le_ker : LinearMap.range Nmod.mulVecLin ≤ LinearMap.ker Amod.mulVecLin := by
  rintro _ ⟨y, rfl⟩
  change (Amod.mulVecLin.comp Nmod.mulVecLin) y = 0
  rw [← Matrix.mulVecLin_mul, Amod_mul_Nmod_eq_zero, Matrix.mulVecLin_zero]
  rfl

/-- Accepted rank bound translated to an upper bound on the actual right nullity. -/
theorem ker_finrank_le_twenty : Module.finrank (ZMod 2) (LinearMap.ker Amod.mulVecLin) ≤ 20 := by
  have hdecomp := LinearMap.finrank_range_add_finrank_ker Amod.mulVecLin
  have hrank := Elkies28.FinalProof.rank_ge_92618
  change 92618 ≤ Module.finrank (ZMod 2) (LinearMap.range Amod.mulVecLin) at hrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdecomp
  omega

/-- **Exact right F2 kernel of the literal retained matrix.** This upgrades the old rank
lower bound and external candidate list to a proved basis of the entire right kernel. -/
theorem ker_eq_Nrange : LinearMap.ker Amod.mulVecLin = LinearMap.range Nmod.mulVecLin := by
  have hfd : Module.finrank (ZMod 2) (LinearMap.range Nmod.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker Amod.mulVecLin) := by
    rw [Nrange_finrank]
    have hge : 20 ≤ Module.finrank (ZMod 2) (LinearMap.ker Amod.mulVecLin) := by
      rw [← Nrange_finrank]
      exact Submodule.finrank_mono Nrange_le_ker
    have hle := ker_finrank_le_twenty
    omega
  exact (Submodule.eq_of_le_of_finrank_eq Nrange_le_ker hfd).symm

#print sig Nrange_finrank
#print sig Nrange_le_ker
#print sig ker_finrank_le_twenty
#print sig ker_eq_Nrange
#print axioms Nrange_finrank
#print axioms Nrange_le_ker
#print axioms ker_finrank_le_twenty
#print axioms ker_eq_Nrange

end Elkies28.K28TwoLocal
