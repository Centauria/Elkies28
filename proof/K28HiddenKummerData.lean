import K28HiddenCharacterBasis
import K28RetainedQuadratic
import K28QuadraticSplitting
import K28OrdinaryKummerRecovery
import K28QuadraticIdealCorrection
import K28Audit.AxiomCheck

open scoped NumberField Classical nonZeroDivisors
open New NumberField IsDedekindDomain IntermediateField

noncomputable section

namespace K28Backward

/-- The trivial ordinary class character gives the trivial Galois character. -/
theorem galoisQZOfClassCharacter_one {K : Type} [Field K] [EmbeddedNumberField K] :
    galoisQZOfClassCharacter
      (1 : ClassGroup (𝓞 K) →* Multiplicative New.QZ) = 0 := by
  ext g
  obtain ⟨x, hx⟩ := New.artinMap_surjective Gal(New.Ω/K)
    (g : TopologicalAbelianization Gal(New.Ω/K))
  rw [galoisQZOfClassCharacter_apply _ x g hx]
  rfl

/-- Reconstruction from ordinary class characters is multiplicative. -/
theorem galoisQZOfClassCharacter_mul {K : Type} [Field K] [EmbeddedNumberField K]
    (κ κ' : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    galoisQZOfClassCharacter (κ * κ') =
      galoisQZOfClassCharacter κ + galoisQZOfClassCharacter κ' := by
  ext g
  obtain ⟨x, hx⟩ := New.artinMap_surjective Gal(New.Ω/K)
    (g : TopologicalAbelianization Gal(New.Ω/K))
  change (galoisQZOfClassCharacter (κ * κ') : Gal(New.Ω/K) → New.QZ) g =
    (galoisQZOfClassCharacter κ : Gal(New.Ω/K) → New.QZ) g +
      (galoisQZOfClassCharacter κ' : Gal(New.Ω/K) → New.QZ) g
  rw [galoisQZOfClassCharacter_apply _ x g hx,
    galoisQZOfClassCharacter_apply κ x g hx,
    galoisQZOfClassCharacter_apply κ' x g hx]
  rfl

end K28Backward

namespace Elkies28.K28HiddenKummerData

open Elkies28.K28HiddenCharacterBasis
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28RetainedQuadratic

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- Lift a hidden binary class character to an ordinary `ℚ/ℤ`-valued character. -/
def hiddenQZ (χ : hiddenCharacters) :
    ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ :=
  K28Backward.quadraticLift χ.1.toMultiplicativeRight

@[simp] theorem hiddenQZ_zero : hiddenQZ 0 = 1 := by
  ext c
  change New.QZ.ofZMod 2 (0 : ZMod 2) = 0
  exact map_zero _

/-- Every lifted hidden character has exponent dividing two. -/
theorem hiddenQZ_sq (χ : hiddenCharacters) : hiddenQZ χ ^ (2 : ℕ) = 1 := by
  ext c
  rw [MonoidHom.pow_apply, _root_.toAdd_pow]
  change (2 : ℕ) • New.QZ.ofZMod 2 (χ.1 (Additive.ofMul c)) = 0
  rw [← map_nsmul]
  have hc : (2 : ℕ) • χ.1 (Additive.ofMul c) = 0 := by
    rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  rw [hc, map_zero]

/-- The lifted hidden character is trivial exactly when its binary character is zero. -/
theorem hiddenQZ_eq_one_iff (χ : hiddenCharacters) : hiddenQZ χ = 1 ↔ χ = 0 := by
  constructor
  · intro h
    have hlift : K28Backward.quadraticLift χ.1.toMultiplicativeRight =
        K28Backward.quadraticLift (0 : OrdinaryClassGroup →+ ZMod 2).toMultiplicativeRight := by
      change hiddenQZ χ = hiddenQZ 0
      rw [hiddenQZ_zero]
      exact h
    have hχ := K28Backward.quadraticLift_injective hlift
    apply Subtype.ext
    ext c
    have hc := DFunLike.congr_fun hχ (Additive.toMul c)
    exact Multiplicative.toAdd.injective hc
  · intro h
    subst χ
    exact hiddenQZ_zero

/-- A hidden character vanishes on every retained finite-prime class. -/
theorem hiddenQZ_retained (χ : hiddenCharacters) (j : Fin 22) :
    hiddenQZ χ (retainedDatum j).primeIdeal.classGroupMk = 1 := by
  apply Multiplicative.toAdd.injective
  change New.QZ.ofZMod 2
    (χ.1 (Additive.ofMul (retainedDatum j).primeIdeal.classGroupMk)) = 0
  rw [← retained_ordinaryClass j, χ.property (retainedSlot j), map_zero]

/-- The genuine Kummer data attached to a hidden quadratic class character. -/
structure HiddenKummerData (χ : hiddenCharacters) where
  a : K28Cubic.Kˣ
  J : (FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K)ˣ
  spanSquare : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (a : K28Cubic.K) =
    (J : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ 2
  positive : New.IsTotallyPositive a.val
  galois : K28Backward.galoisQZOfClassCharacter (hiddenQZ χ) = New.quadQZChar a
  localSquare : ∀ j : Fin 22,
    IsSquare (algebraMap K28Cubic.K
      (New.LocField (retainedDatum j).primeIdeal) a.val)

/-- Construct a totally positive Kummer radicand with all 22 retained local square certificates. -/
def hiddenKummerData (χ : hiddenCharacters) : HiddenKummerData χ := by
  by_cases hχ : χ = 0
  · subst χ
    exact
      { a := 1
        J := 1
        spanSquare := by simp
        positive := by
          intro φ
          simp
        galois := by
          rw [hiddenQZ_zero, K28Backward.galoisQZOfClassCharacter_one]
          exact ((New.quadQZChar_eq_zero_iff_isSquare (1 : K28Cubic.Kˣ)).2
            ⟨1, by simp⟩).symm
        localSquare := by
          intro j
          exact ⟨1, by simp⟩ }
  · choose α a hα hαtop using
      K28Backward.exists_kummer_radical_of_nontrivial (hiddenQZ χ)
        (hiddenQZ_sq χ) ((hiddenQZ_eq_one_iff χ).not.mpr hχ)
    choose J hJ hJ2 using
      Elkies28.K28QuadraticIdealCorrection.exists_twoTorsion_correction_of_classCharacter
        (hiddenQZ_sq χ) hα hαtop
    exact
      { a := a
        J := J
        spanSquare := hJ
        positive := K28Backward.isTotallyPositive_of_classCharacter
          (hiddenQZ_sq χ) hα hαtop
        galois := K28Backward.galoisQZOfClassCharacter_eq_quadQZChar
          (hiddenQZ_sq χ) hα hαtop
        localSquare := by
          intro j
          exact K28Backward.isSquare_loc_of_classCharacter_prime_trivial_unrestricted
            (hiddenQZ_sq χ) hα hαtop (hiddenQZ_retained χ j) }

/-- Total positivity of the chosen hidden Kummer radicand. -/
theorem hiddenKummerData_positive (χ : hiddenCharacters) :
    New.IsTotallyPositive (hiddenKummerData χ).a.val :=
  (hiddenKummerData χ).positive

/-- The chosen radicand represents the hidden character under the Kummer/Artin dictionary. -/
theorem hiddenKummerData_galois (χ : hiddenCharacters) :
    K28Backward.galoisQZOfClassCharacter (hiddenQZ χ) =
      New.quadQZChar (hiddenKummerData χ).a :=
  (hiddenKummerData χ).galois

/-- The chosen radicand is a square in every retained finite completion. -/
theorem hiddenKummerData_localSquare (χ : hiddenCharacters) (j : Fin 22) :
    IsSquare (algebraMap K28Cubic.K
      (New.LocField (retainedDatum j).primeIdeal) (hiddenKummerData χ).a.val) :=
  (hiddenKummerData χ).localSquare j

/-- The chosen radicand has a genuine fractional-ideal square root. -/
theorem hiddenKummerData_spanSquare (χ : hiddenCharacters) :
    FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ ((hiddenKummerData χ).a : K28Cubic.K) =
      ((hiddenKummerData χ).J : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ 2 :=
  (hiddenKummerData χ).spanSquare

#print sig K28Backward.galoisQZOfClassCharacter_one
#print sig K28Backward.galoisQZOfClassCharacter_mul
#print sig hiddenQZ
#print sig hiddenQZ_zero
#print sig hiddenQZ_sq
#print sig hiddenQZ_eq_one_iff
#print sig hiddenQZ_retained
#print sig HiddenKummerData
#print sig hiddenKummerData
#print sig hiddenKummerData_positive
#print sig hiddenKummerData_galois
#print sig hiddenKummerData_localSquare
#print sig hiddenKummerData_spanSquare

#print axioms K28Backward.galoisQZOfClassCharacter_one
#print axioms K28Backward.galoisQZOfClassCharacter_mul
#print axioms hiddenQZ
#print axioms hiddenQZ_zero
#print axioms hiddenQZ_sq
#print axioms hiddenQZ_eq_one_iff
#print axioms hiddenQZ_retained
#print axioms HiddenKummerData
#print axioms hiddenKummerData
#print axioms hiddenKummerData_positive
#print axioms hiddenKummerData_galois
#print axioms hiddenKummerData_localSquare
#print axioms hiddenKummerData_spanSquare

assert_axioms_only K28Backward.galoisQZOfClassCharacter_one
assert_axioms_only K28Backward.galoisQZOfClassCharacter_mul
assert_axioms_only hiddenQZ hiddenQZ_zero hiddenQZ_sq hiddenQZ_eq_one_iff hiddenQZ_retained
assert_axioms_only HiddenKummerData hiddenKummerData
assert_axioms_only hiddenKummerData_positive hiddenKummerData_galois hiddenKummerData_localSquare
assert_axioms_only hiddenKummerData_spanSquare

end Elkies28.K28HiddenKummerData
