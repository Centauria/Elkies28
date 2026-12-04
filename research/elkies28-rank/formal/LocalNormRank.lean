import LocalRankMatrix

open Module

namespace Elkies28.LocalNorm

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] {ι : Type*}

/-- The precise rank requirement for local conditions to cut a candidate space
back to a known subspace `U`.  The rank has to be seen on the extra candidate
directions; a rank computed only on `U` is not an input to this theorem. -/
theorem eq_commonKernel_of_dim_bounds
    (U : Submodule (ZMod 2) V) (φ : ι → (V →ₗ[ZMod 2] ZMod 2))
    (hle : U ≤ ⨅ i, (φ i).ker)
    (hrank : finrank (ZMod 2) V - finrank (ZMod 2) U ≤
      finrank (ZMod 2) (LinearMap.range (LocalRank.evalFamily φ))) :
    U = ⨅ i, (φ i).ker := by
  apply Submodule.eq_of_le_of_finrank_le hle
  have hdim := LocalRank.finrank_commonKernel_add_finrank_range φ
  have hUV : finrank (ZMod 2) U ≤ finrank (ZMod 2) V := Submodule.finrank_le U
  omega

/-- Numerical form relevant to the conditional `31`-dimensional candidate:
three independent local checks on the extra directions suffice.  This theorem
does not supply either the candidate presentation or those three ranks. -/
theorem eq_commonKernel_of_dim_le_31_of_dim_eq_28
    (U : Submodule (ZMod 2) V) (φ : ι → (V →ₗ[ZMod 2] ZMod 2))
    (hle : U ≤ ⨅ i, (φ i).ker)
    (hU : finrank (ZMod 2) U = 28) (hV : finrank (ZMod 2) V ≤ 31)
    (hrank : 3 ≤ finrank (ZMod 2)
      (LinearMap.range (LocalRank.evalFamily φ))) :
    U = ⨅ i, (φ i).ker := by
  apply eq_commonKernel_of_dim_bounds U φ hle
  omega

#print axioms Elkies28.LocalNorm.eq_commonKernel_of_dim_bounds
#print axioms Elkies28.LocalNorm.eq_commonKernel_of_dim_le_31_of_dim_eq_28

end Elkies28.LocalNorm
