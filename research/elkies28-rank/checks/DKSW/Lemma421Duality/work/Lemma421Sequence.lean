import Lemma421FullDuality

/-!
# Lemma 4.21 with the torsion-dual left term

This file transports the exact R45 sequence along the newly proved
presentation-cokernel/torsion-dual equivalence.  It is the abstract
homological form of DKSW (85), not a CM-field or arithmetic-input producer.
-/

noncomputable section

namespace DKSW.Lemma421

open CategoryTheory

local instance sequenceQuotientIntModule (B : Type) [AddCommGroup B] [Module ℤ B]
    (p : Submodule ℤ B) : Module ℤ (B ⧸ p) :=
  Submodule.Quotient.module p

/-- The map from the torsion character module to R45's large transpose
cokernel, obtained by following the new identification with the original
local cokernel map. -/
def torsionDualSelmerMap {V Q B : Type} [AddCommGroup V]
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ V] [Module ℤ Q]
    [Module ℤ B] (q : V →ₗ[ℤ] Q) (k : Q →ₗ[ℤ] B)
    [Module.Free ℤ B] [Module.Finite ℤ (B ⧸ LinearMap.range k)]
    (hk : Function.Injective k) :
    CharacterModule (AddCommGroup.torsion (B ⧸ LinearMap.range k)) →ₗ[ℤ]
      transposeCoker (k.comp q) :=
  (localCokernelMap q k).comp
    (transposeCokerAddTorsionCharacterModuleAddEquiv k hk).symm.toIntLinearEquiv.toLinearMap

/-- **The abstract Lemma 4.21 sequence with its torsion-dual left term.**
The middle and right terms, maps, and all R45 hypotheses are unchanged. -/
theorem shortExact_torsionDualSelmerMap_transposeProjection
    {U V Q B : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ U] [Module ℤ V] [Module ℤ Q]
    [Module ℤ B] (i : U →ₗ[ℤ] V) (q : V →ₗ[ℤ] Q) (k : Q →ₗ[ℤ] B)
    [Module.Free ℤ Q] [Module.Free ℤ B]
    [Module.Finite ℤ (B ⧸ LinearMap.range k)]
    (hki : (k.comp q).comp i = 0) (hk : Function.Injective k)
    (hi : Function.Injective i) (hq : Function.Surjective q) (hiq : Function.Exact i q) :
    Function.Injective (torsionDualSelmerMap q k hk) ∧
      Function.Exact (torsionDualSelmerMap q k hk) (transposeProjection i q k hki) ∧
      Function.Surjective (transposeProjection i q k hki) := by
  have hR := shortExact_localCokernelMap_transposeProjection_of_free
    i q k hki hi hq hiq
  refine ⟨?_, ?_, hR.2.2⟩
  · intro x y hxy
    apply (transposeCokerAddTorsionCharacterModuleAddEquiv k hk).symm.injective
    apply localCokernelMap_injective q k hq
    exact hxy
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (hR.2.1 y).1 hy
      refine ⟨transposeCokerAddTorsionCharacterModuleAddEquiv k hk x, ?_⟩
      change localCokernelMap q k
        ((transposeCokerAddTorsionCharacterModuleAddEquiv k hk).symm
          (transposeCokerAddTorsionCharacterModuleAddEquiv k hk x)) = y
      rw [AddEquiv.symm_apply_apply]
      exact hx
    · rintro ⟨x, rfl⟩
      apply (hR.2.1 _).2
      exact ⟨(transposeCokerAddTorsionCharacterModuleAddEquiv k hk).symm x, rfl⟩

end DKSW.Lemma421

end
