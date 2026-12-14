import K28ActualKummerCharacter
import K28QuadraticBackward
import K28Audit.AxiomCheck

/-!
# Ordinary class-field recovery of a quadratic Kummer character

This file compares the ordinary ideal-class character obtained from the forward
Kummer/Artin construction with the character reconstructed from class-field
theory.  It uses no generation, residue-matrix, or retained-coordinate
hypothesis.  In particular, the `S`-integer descent theorem at the end is only
a compatibility statement for the existing `descendExtended` construction.
-/

open scoped NumberField Classical
open New IsDedekindDomain

noncomputable section

namespace K28Backward

/-- Canonically view a multiplicative `ZMod 2`-valued character as a
multiplicative `ℚ/ℤ`-valued character, using the order-two embedding
`New.QZ.ofZMod 2`. -/
def quadraticLift {C : Type*} [CommGroup C]
    (χ : C →* Multiplicative (ZMod 2)) : C →* Multiplicative New.QZ :=
  ((New.QZ.ofZMod 2).comp χ.toAdditiveLeft).toMultiplicativeRight

@[simp] lemma quadraticLift_apply {C : Type*} [CommGroup C]
    (χ : C →* Multiplicative (ZMod 2)) (c : C) :
    quadraticLift χ c =
      Multiplicative.ofAdd (New.QZ.ofZMod 2 (χ c).toAdd) := rfl

/-- The order-two embedding is injective on class characters. -/
theorem quadraticLift_injective {C : Type*} [CommGroup C] :
    Function.Injective (@quadraticLift C _) := by
  intro χ χ' h
  ext c
  apply Multiplicative.toAdd.injective
  apply New.QZ.ofZMod_injective (n := 2)
  have hc := congrArg (fun κ : C →* Multiplicative New.QZ ↦ (κ c).toAdd) h
  exact hc

/-- Equality of the reconstructed Galois characters detects the original
ordinary class character.  This uses only Artin and idele-class surjectivity. -/
theorem galoisQZOfClassCharacter_injective {K : Type} [Field K]
    [EmbeddedNumberField K] :
    Function.Injective (@galoisQZOfClassCharacter K _ _) := by
  intro κ κ' h
  ext c
  obtain ⟨a, rfl⟩ := ideleClassHom_surjective K c
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.artinMap Gal(New.Ω/K) a)
  apply Multiplicative.toAdd.injective
  rw [← galoisQZOfClassCharacter_apply κ a g hg.symm,
    ← galoisQZOfClassCharacter_apply κ' a g hg.symm, h]

section OrdinaryKummer

variable {K : Type} [Field K] [EmbeddedNumberField K]

/-- The `ℚ/ℤ`-valued lift of the forward ordinary quadratic Kummer class
character.  All four local inputs are exactly those of `quadClassCharacter`:
total positivity, oddness outside `S`, even valuation logarithms outside `S`,
and local squareness on `S`. -/
noncomputable def ordinaryKummerClassCharacter (S : Set (New.FinPlace K)) (a : Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation K a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap K (New.LocField v) a.val)) :
    ClassGroup (𝓞 K) →* Multiplicative New.QZ :=
  quadraticLift (Elkies28.KummerArtinBridge.quadClassCharacter S a ha hodd heven hsq)

/-- On each ordinary ideal class, the lifted character is exactly the canonical
order-two lift of the forward `quadClassCharacter`. -/
@[simp] lemma ordinaryKummerClassCharacter_apply (S : Set (New.FinPlace K)) (a : Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation K a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap K (New.LocField v) a.val))
    (c : ClassGroup (𝓞 K)) :
    ordinaryKummerClassCharacter S a ha hodd heven hsq c =
      Multiplicative.ofAdd (New.QZ.ofZMod 2
        (Elkies28.KummerArtinBridge.quadClassCharacter S a ha hodd heven hsq c).toAdd) := rfl

/-- **Ordinary CFT/Kummer recovery.**  The Galois character reconstructed from
the lifted forward ordinary class character is the genuine quadratic Kummer
character of `a`, on the whole Galois group. -/
theorem galoisQZOfClassCharacter_ordinaryKummerClassCharacter
    (S : Set (New.FinPlace K)) (a : Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation K a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap K (New.LocField v) a.val)) :
    galoisQZOfClassCharacter (ordinaryKummerClassCharacter S a ha hodd heven hsq) =
      New.quadQZChar a := by
  classical
  ext g
  obtain ⟨x, hx⟩ := New.artinMap_surjective Gal(New.Ω/K)
    (g : TopologicalAbelianization Gal(New.Ω/K))
  rw [galoisQZOfClassCharacter_apply _ x g hx]
  change New.QZ.ofZMod 2
    ((Elkies28.KummerArtinBridge.quadClassCharacter S a ha hodd heven hsq
      (Elkies28.KummerArtinBridge.ideleClassHom K x)).toAdd) = _
  rw [Elkies28.KummerArtinBridge.quadClassCharacter,
    Elkies28.KummerArtinBridge.quadraticClassCharacter,
    Elkies28.KummerArtinBridge.ordinaryClassCharacter_ideleClassHom]
  calc
    New.QZ.ofZMod 2
        (Elkies28.KummerArtinBridge.quadraticIdeleCharacter (New.quadQZChar a)
          (Elkies28.KummerArtinBridge.two_nsmul_quadQZChar_apply a) x).toAdd =
        (New.QZChar.abelianLift (New.quadQZChar a)
          (New.artinMap Gal(New.Ω/K) x)).toAdd := by
      exact congrArg Multiplicative.toAdd
        (Elkies28.KummerArtinBridge.ofZMod_quadraticIdeleCharacter (New.quadQZChar a)
          (Elkies28.KummerArtinBridge.two_nsmul_quadQZChar_apply a) x)
    _ = (New.quadQZChar a : Gal(New.Ω/K) → New.QZ) g := by
      rw [hx, New.QZChar.abelianLift_mk]
      rfl

/-- The existing ordinary-to-localized descent is compatible with the forward
Kummer character; the codomain here remains `ZMod 2`, before `quadraticLift`. -/
lemma descendExtended_quadClassCharacter (S : Set (New.FinPlace K)) (a : Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation K a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap K (New.LocField v) a.val))
    (hdesc : ∀ v ∈ S,
      Elkies28.KummerArtinBridge.quadClassCharacter S a ha hodd heven hsq
        v.classGroupMk = 1) :
    Elkies28.KummerArtinBridge.descendExtended S
      (Elkies28.KummerArtinBridge.quadClassCharacter S a ha hodd heven hsq) hdesc =
      Elkies28.KummerArtinBridge.quadLocalizedClassCharacter S a ha hodd heven hsq := rfl

/-- An ordinary `ℚ/ℤ`-valued class character is determined by its Galois
character: if the latter is `quadQZChar a`, the former is the forward lift. -/
theorem eq_ordinaryKummerClassCharacter_of_galoisQZOfClassCharacter_eq
    (S : Set (New.FinPlace K)) (a : Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation K a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap K (New.LocField v) a.val))
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ}
    (hκ : galoisQZOfClassCharacter κ = New.quadQZChar a) :
    κ = ordinaryKummerClassCharacter S a ha hodd heven hsq := by
  apply galoisQZOfClassCharacter_injective
  exact hκ.trans
    (galoisQZOfClassCharacter_ordinaryKummerClassCharacter S a ha hodd heven hsq).symm

/-- Uniqueness for an explicitly given underlying `ZMod 2`-valued ordinary
class character. -/
theorem eq_quadClassCharacter_of_galoisQZOfClassCharacter_quadraticLift_eq
    (S : Set (New.FinPlace K)) (a : Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation K a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap K (New.LocField v) a.val))
    {χ : ClassGroup (𝓞 K) →* Multiplicative (ZMod 2)}
    (hχ : galoisQZOfClassCharacter (quadraticLift χ) = New.quadQZChar a) :
    χ = Elkies28.KummerArtinBridge.quadClassCharacter S a ha hodd heven hsq := by
  apply quadraticLift_injective
  exact eq_ordinaryKummerClassCharacter_of_galoisQZOfClassCharacter_eq
    S a ha hodd heven hsq hχ

/-- Pointwise form of the uniqueness of the underlying `ZMod 2` class character. -/
theorem quadClassCharacter_apply_eq_of_galoisQZOfClassCharacter_quadraticLift_eq
    (S : Set (New.FinPlace K)) (a : Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation K a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap K (New.LocField v) a.val))
    {χ : ClassGroup (𝓞 K) →* Multiplicative (ZMod 2)}
    (hχ : galoisQZOfClassCharacter (quadraticLift χ) = New.quadQZChar a)
    (c : ClassGroup (𝓞 K)) :
    χ c = Elkies28.KummerArtinBridge.quadClassCharacter S a ha hodd heven hsq c := by
  exact DFunLike.congr_fun
    (eq_quadClassCharacter_of_galoisQZOfClassCharacter_quadraticLift_eq
      S a ha hodd heven hsq hχ) c

end OrdinaryKummer

#print sig quadraticLift
#print sig quadraticLift_apply
#print sig quadraticLift_injective
#print sig galoisQZOfClassCharacter_injective
#print sig ordinaryKummerClassCharacter
#print sig ordinaryKummerClassCharacter_apply
#print sig galoisQZOfClassCharacter_ordinaryKummerClassCharacter
#print sig descendExtended_quadClassCharacter
#print sig eq_ordinaryKummerClassCharacter_of_galoisQZOfClassCharacter_eq
#print sig eq_quadClassCharacter_of_galoisQZOfClassCharacter_quadraticLift_eq
#print sig quadClassCharacter_apply_eq_of_galoisQZOfClassCharacter_quadraticLift_eq

assert_axioms_only quadraticLift quadraticLift_apply quadraticLift_injective
assert_axioms_only galoisQZOfClassCharacter_injective
assert_axioms_only ordinaryKummerClassCharacter ordinaryKummerClassCharacter_apply
assert_axioms_only galoisQZOfClassCharacter_ordinaryKummerClassCharacter
assert_axioms_only descendExtended_quadClassCharacter
assert_axioms_only eq_ordinaryKummerClassCharacter_of_galoisQZOfClassCharacter_eq
assert_axioms_only eq_quadClassCharacter_of_galoisQZOfClassCharacter_quadraticLift_eq
assert_axioms_only quadClassCharacter_apply_eq_of_galoisQZOfClassCharacter_quadraticLift_eq

end K28Backward
