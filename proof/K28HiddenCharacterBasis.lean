import K28OrdinaryPresentation
import K28Audit.AxiomCheck

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

namespace Elkies28.K28HiddenCharacterBasis

open Elkies28.K28OrdinaryPresentation

/-- The additive ordinary ideal-class group underlying the retained presentation. -/
abbrev OrdinaryClassGroup : Type := Additive (ClassGroup (𝓞 K28Cubic.K))

/-- Quadratic additive class characters which vanish on every retained generator. -/
def hiddenCharacters : AddSubgroup (OrdinaryClassGroup →+ ZMod 2) where
  carrier := {χ | ∀ j : Fin 92638, χ (ordinaryClass j) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro χ ψ hχ hψ j
    simp [hχ j, hψ j]
  neg_mem' := by
    intro χ hχ j
    simp [hχ j]

/-- The hidden character group has exponent two. -/
lemma two_nsmul_hiddenCharacters (χ : hiddenCharacters) : (2 : ℕ) • χ = 0 := by
  ext c
  change (2 : ℕ) • χ.1 c = 0
  rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]

/-- The hidden character space is finite, since it embeds in functions on the finite class group. -/
instance hiddenCharactersFinite : Finite hiddenCharacters := by
  let _ : Finite (ClassGroup (𝓞 K28Cubic.K)) := K28Cubic.finite_classGroup
  apply Finite.of_injective
    (fun χ : hiddenCharacters => (χ.1 : OrdinaryClassGroup → ZMod 2))
  intro χ ψ h
  apply Subtype.ext
  ext x
  exact congrFun h x

/-- The canonical `𝔽₂`-vector-space structure on hidden quadratic characters. -/
noncomputable instance hiddenCharactersModule : Module (ZMod 2) hiddenCharacters :=
  AddCommGroup.zmodModule two_nsmul_hiddenCharacters

/-- Use the module scalar action in preference to the generic additive `ZMod` action. -/
noncomputable instance hiddenCharactersSMul : SMul (ZMod 2) hiddenCharacters :=
  hiddenCharactersModule.toSMul

noncomputable instance hiddenCharactersModuleFinite : Module.Finite (ZMod 2) hiddenCharacters :=
  Module.Finite.of_finite

/-- The finite `𝔽₂`-dimension of the hidden character space. -/
def hiddenDim : ℕ := Module.finrank (ZMod 2) hiddenCharacters

/-- A chosen finite basis of the hidden quadratic character space. -/
def hiddenBasis : Module.Basis (Fin hiddenDim) (ZMod 2) hiddenCharacters :=
  Module.finBasis (ZMod 2) hiddenCharacters

/-- The chosen hidden-character basis is linearly independent. -/
theorem hiddenBasis_linearIndependent : LinearIndependent (ZMod 2) hiddenBasis :=
  hiddenBasis.linearIndependent

/-- A linear relation among the chosen hidden-character basis vectors is trivial. -/
theorem hidden_sum_eq_zero (c : Fin hiddenDim → ZMod 2)
    (h : ∑ i, c i • hiddenBasis i = 0) : c = 0 := by
  funext i
  exact Fintype.linearIndependent_iff.1 hiddenBasis_linearIndependent c h i

#print sig hiddenCharacters
#print sig hiddenDim
#print sig hiddenBasis
#print sig hiddenBasis_linearIndependent
#print sig hidden_sum_eq_zero

#print axioms hiddenCharacters
#print axioms hiddenDim
#print axioms hiddenBasis
#print axioms hiddenBasis_linearIndependent
#print axioms hidden_sum_eq_zero

assert_axioms_only hiddenCharacters hiddenDim hiddenBasis
assert_axioms_only hiddenBasis_linearIndependent hidden_sum_eq_zero

end Elkies28.K28HiddenCharacterBasis
