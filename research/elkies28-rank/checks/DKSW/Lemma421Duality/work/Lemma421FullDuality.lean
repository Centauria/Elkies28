import Lemma421MixedTorsion

/-!
# The complete algebraic duality component of DKSW Lemma 4.21

This file composes the presentation-cokernel and torsion identifications.  It
keeps the original R45 cokernel and cokernel module throughout: no replacement
Selmer module or annihilation statement is introduced.
-/

noncomputable section

namespace DKSW.Lemma421

open CategoryTheory

local instance fullQuotientIntModule (B : Type) [AddCommGroup B] [Module ℤ B]
    (p : Submodule ℤ B) : Module ℤ (B ⧸ p) :=
  Submodule.Quotient.module p

/-- **Transpose cokernel to the torsion character module.**  For an injective
`k : Q → B` with `B` free and finitely generated cokernel, R45's literal
`Dual Q / range k.dualMap` is the `ℚ/ℤ` character module of the torsion
submodule of the same cokernel `B / range k`. -/
def transposeCokerTorsionCharacterModuleAddEquiv {Q B : Type}
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ Q] [Module ℤ B]
    (k : Q →ₗ[ℤ] B) [Module.Free ℤ B] [Module.Finite ℤ (B ⧸ LinearMap.range k)]
    (hk : Function.Injective k) :
    transposeCoker k ≃+ CharacterModule (Submodule.torsion ℤ (B ⧸ LinearMap.range k)) :=
  (transposeCokerExtEquiv k hk).toAddEquiv.trans
    (finiteExtTorsionCharacterModuleAddEquiv (B ⧸ LinearMap.range k))


/-- Precomposition with an additive equivalence identifies the corresponding
rational-circle character modules, without choosing module structures on the
character groups. -/
def characterModuleAddCongr {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : CharacterModule A ≃+ CharacterModule B where
  toFun f := f.comp e.symm.toAddMonoidHom
  invFun f := f.comp e.toAddMonoidHom
  left_inv f := by
    ext x
    exact congrArg f (e.symm_apply_apply x)
  right_inv f := by
    ext x
    exact congrArg f (e.apply_symm_apply x)
  map_add' f g := by
    ext x
    rfl

/-- The same identification with the ordinary additive torsion subgroup, the
literal subgroup used in the statement of Lemma 4.21. -/
def transposeCokerAddTorsionCharacterModuleAddEquiv {Q B : Type}
    [AddCommGroup Q] [AddCommGroup B] [Module ℤ Q] [Module ℤ B]
    (k : Q →ₗ[ℤ] B) [Module.Free ℤ B] [Module.Finite ℤ (B ⧸ LinearMap.range k)]
    (hk : Function.Injective k) :
    transposeCoker k ≃+ CharacterModule (AddCommGroup.torsion (B ⧸ LinearMap.range k)) :=
  (transposeCokerTorsionCharacterModuleAddEquiv k hk).trans
    (characterModuleAddCongr (torsionSubmoduleAddEquiv (B ⧸ LinearMap.range k)))

end DKSW.Lemma421

end
