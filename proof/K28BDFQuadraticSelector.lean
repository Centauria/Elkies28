import K28QuadraticFrobenius
import BDFAdapter
import K28Audit.AxiomCheck

/-!
# The quadratic BDF obstruction character

This module implements the finite character-selection step of the quadratic BDF
criterion. It does not assume generation, an analytic nonvanishing statement, or a
class presentation. From nongeneration of `C/2C` by a set `B`, the existing
`F2Duality` theorem gives a nonzero additive character to `ZMod 2`. The canonical
embedding `QZ.ofZMod 2` turns it into the multiplicative quadratic class character
used by the backward class-field dictionary.

The final K28 statement is an unconditional dichotomy at the literal cutoff
`200440`: either the small prime classes generate modulo squares, or there is a
nonprincipal modulus-one ray character which is trivial on every small prime and
whose entire Hecke function is the Artin function of the selected quadratic class
character.
-/

open scoped NumberField
open IsDedekindDomain
open New

namespace Elkies28.BDFExact

noncomputable section

/-- Convert an additive `ZMod 2`-valued character to the multiplicative
`ℚ/ℤ`-valued character used in the class-field dictionary. -/
def quadraticClassCharacter {C : Type*} [CommGroup C]
    (χ : Additive C →+ ZMod 2) : C →* Multiplicative New.QZ :=
  ((New.QZ.ofZMod 2).comp χ).toMultiplicativeRight

lemma quadraticClassCharacter_apply {C : Type*} [CommGroup C]
    (χ : Additive C →+ ZMod 2) (c : C) :
    quadraticClassCharacter χ c =
      Multiplicative.ofAdd (New.QZ.ofZMod 2 (χ (Additive.ofMul c))) := rfl

lemma quadraticClassCharacter_sq {C : Type*} [CommGroup C]
    (χ : Additive C →+ ZMod 2) : quadraticClassCharacter χ ^ (2 : ℕ) = 1 := by
  ext c
  apply Multiplicative.toAdd.injective
  simp only [MonoidHom.pow_apply, pow_two, quadraticClassCharacter_apply]
  change New.QZ.ofZMod 2 (χ (Additive.ofMul c)) +
    New.QZ.ofZMod 2 (χ (Additive.ofMul c)) = 0
  rw [← map_add]
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [h, map_zero]

lemma quadraticClassCharacter_ne_one {C : Type*} [CommGroup C]
    (χ : Additive C →+ ZMod 2) (hχ : χ ≠ 0) :
    quadraticClassCharacter χ ≠ 1 := by
  intro h
  apply hχ
  refine AddMonoidHom.ext fun a ↦ ?_
  apply New.QZ.ofZMod_injective (n := 2)
  have ha := congrArg
    (fun k : C →* Multiplicative New.QZ ↦ (k (Additive.toMul a)).toAdd) h
  simpa [quadraticClassCharacter_apply] using ha

lemma quadraticClassCharacter_eq_one {C : Type*} [CommGroup C]
    (χ : Additive C →+ ZMod 2) {c : C}
    (hc : χ (Additive.ofMul c) = 0) : quadraticClassCharacter χ c = 1 := by
  apply Multiplicative.toAdd.injective
  simp [quadraticClassCharacter_apply, hc]

/-- The finite algebraic operation behind the quadratic BDF contradiction:
nongeneration produces a nonprincipal quadratic character trivial on the proposed
factor base. No finiteness or analytic hypothesis is needed. -/
theorem exists_quadraticClassCharacter_of_not_twoSpan
    {C : Type*} [CommGroup C] (B : Set C)
    (h : F2Duality.twoSpan (Additive C) (Additive.ofMul '' B) ≠ ⊤) :
    ∃ κ : C →* Multiplicative New.QZ,
      κ ^ (2 : ℕ) = 1 ∧ κ ≠ 1 ∧ ∀ b ∈ B, κ b = 1 := by
  obtain ⟨χ, hχ0, hχB⟩ :=
    F2Duality.exists_char_of_not_generates (Additive C) (Additive.ofMul '' B) h
  refine ⟨quadraticClassCharacter χ, quadraticClassCharacter_sq χ,
    quadraticClassCharacter_ne_one χ hχ0, ?_⟩
  intro b hb
  exact quadraticClassCharacter_eq_one χ (hχB (Additive.ofMul b) ⟨b, hb, rfl⟩)

/-- Premise-free form of the selector: generation and a quadratic obstruction
character are the two exhaustive alternatives. -/
theorem twoSpan_eq_top_or_exists_quadraticClassCharacter
    (C : Type*) [CommGroup C] (B : Set C) :
    F2Duality.twoSpan (Additive C) (Additive.ofMul '' B) = ⊤ ∨
      ∃ κ : C →* Multiplicative New.QZ,
        κ ^ (2 : ℕ) = 1 ∧ κ ≠ 1 ∧ ∀ b ∈ B, κ b = 1 := by
  by_cases h : F2Duality.twoSpan (Additive C) (Additive.ofMul '' B) = ⊤
  · exact Or.inl h
  · exact Or.inr (exists_quadraticClassCharacter_of_not_twoSpan B h)

/-- K28 finite quadratic BDF dichotomy at an arbitrary cutoff. -/
theorem k28_twoSpan_or_quadraticClassCharacter (T : ℕ) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Additive.ofMul '' smallPrimeClasses K28Cubic.K T) = ⊤ ∨
      ∃ κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ,
        κ ^ (2 : ℕ) = 1 ∧ κ ≠ 1 ∧
          ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
            v.asIdeal.absNorm < T → κ v.classGroupMk = 1 := by
  rcases twoSpan_eq_top_or_exists_quadraticClassCharacter
      (ClassGroup (𝓞 K28Cubic.K)) (smallPrimeClasses K28Cubic.K T) with h | h
  · exact Or.inl h
  · obtain ⟨κ, hκ2, hκ, hκsmall⟩ := h
    refine Or.inr ⟨κ, hκ2, hκ, fun v hv ↦ hκsmall v.classGroupMk ?_⟩
    exact ⟨v, hv, rfl⟩

/-- The original literal-cutoff statement, retained as a specialization. -/
theorem k28_200440_twoSpan_or_quadraticClassCharacter :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Additive.ofMul '' smallPrimeClasses K28Cubic.K 200440) = ⊤ ∨
      ∃ κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ,
        κ ^ (2 : ℕ) = 1 ∧ κ ≠ 1 ∧
          ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
            v.asIdeal.absNorm < 200440 → κ v.classGroupMk = 1 :=
  k28_twoSpan_or_quadraticClassCharacter 200440

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- Literal K28 quadratic BDF dichotomy, with the obstruction transported through
the independently verified backward class-field/ray-class dictionary. -/
theorem k28_twoSpan_or_rayClassObstructor (T : ℕ) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Additive.ofMul '' smallPrimeClasses K28Cubic.K T) = ⊤ ∨
      ∃ (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ)
        (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
        (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
        κ ^ (2 : ℕ) = 1 ∧ κ ≠ 1 ∧ m = ⊤ ∧ ¬ χ.IsPrincipal ∧
        (∀ v : New.FinPlace K28Cubic.K,
          v.asIdeal.absNorm < T → χ v.asIdeal = 1) ∧
        New.entireRayHeckeL K28Cubic.K χ =
          New.QZChar.artinHeckeL (K28Backward.galoisQZOfClassCharacter κ) := by
  rcases k28_twoSpan_or_quadraticClassCharacter T with h | h
  · exact Or.inl h
  · obtain ⟨κ, hκ2, hκ, hκsmall⟩ := h
    obtain ⟨m, hm, χ, hmtop, hχnon, hprime, hL⟩ :=
      K28Backward.k28_ray_class_dictionary hκ2 hκ
    refine Or.inr ⟨κ, m, hm, χ, hκ2, hκ, hmtop, hχnon, ?_, hL⟩
    intro v hv
    rw [hprime v, hκsmall v hv]
    simp

/-- The original literal-cutoff ray-class obstruction, retained as a
specialization of the arbitrary-cutoff theorem. -/
theorem k28_200440_twoSpan_or_rayClassObstructor :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Additive.ofMul '' smallPrimeClasses K28Cubic.K 200440) = ⊤ ∨
      ∃ (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ)
        (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
        (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
        κ ^ (2 : ℕ) = 1 ∧ κ ≠ 1 ∧ m = ⊤ ∧ ¬ χ.IsPrincipal ∧
        (∀ v : New.FinPlace K28Cubic.K,
          v.asIdeal.absNorm < 200440 → χ v.asIdeal = 1) ∧
        New.entireRayHeckeL K28Cubic.K χ =
          New.QZChar.artinHeckeL (K28Backward.galoisQZOfClassCharacter κ) :=
  k28_twoSpan_or_rayClassObstructor 200440

#print sig quadraticClassCharacter
#print sig exists_quadraticClassCharacter_of_not_twoSpan
#print sig twoSpan_eq_top_or_exists_quadraticClassCharacter
#print sig k28_twoSpan_or_quadraticClassCharacter
#print sig k28_twoSpan_or_rayClassObstructor
#print sig k28_200440_twoSpan_or_quadraticClassCharacter
#print sig k28_200440_twoSpan_or_rayClassObstructor

#print axioms quadraticClassCharacter_sq
#print axioms quadraticClassCharacter_ne_one
#print axioms exists_quadraticClassCharacter_of_not_twoSpan
#print axioms twoSpan_eq_top_or_exists_quadraticClassCharacter
#print axioms k28_200440_twoSpan_or_quadraticClassCharacter
#print axioms k28_200440_twoSpan_or_rayClassObstructor

assert_axioms_only k28_twoSpan_or_quadraticClassCharacter
assert_axioms_only k28_twoSpan_or_rayClassObstructor

end
end Elkies28.BDFExact
