import K28KummerArtinBridge
import K28LargeRamifiedW
import K28SmallPlaceOdd

set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module
open scoped nonZeroDivisors

namespace Elkies28.K28ActualKummerCharacter

noncomputable section

open Elkies28.KummerArtinBridge
open Elkies28.LargeRamifiedFactorCover
open Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- Transport a prime ideal class from the normalized-factor integers to K28. -/
lemma factorClassGroupEquiv_transport (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    factorClassGroupEquiv_K28 (ofK28 v).classGroupMk = v.classGroupMk := by
  rw [factorClassGroupEquiv_K28, HeightOneSpectrum.classGroupMk,
    HeightOneSpectrum.classGroupMk, ClassGroup.mulEquiv_mk0]
  apply congrArg (fun I : (Ideal (𝓞 K28Cubic.K))⁰ => ClassGroup.mk0 I)
  apply Subtype.ext
  exact Ideal.map_comap_eq_self_of_equiv factorIntegersRingEquiv_K28 v.asIdeal

/-- The ordinary K28 class character attached to a genuinely certified Kummer element. -/
noncomputable def ordinaryCharacter (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)) :
    ClassGroup (𝓞 K28Cubic.K) →* Multiplicative (ZMod 2) :=
  quadClassCharacter smallKPlaces a ha hodd heven hsq

/-- The same character on the literal normalized-factor integral closure. -/
noncomputable def factorCharacter (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)) :
    ClassGroup FactorIntegers →* Multiplicative (ZMod 2) :=
  (ordinaryCharacter a ha hodd heven hsq).comp factorClassGroupEquiv_K28.toMonoidHom

lemma factorCharacter_apply_ofK28 (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val))
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    factorCharacter a ha hodd heven hsq (ofK28 v).classGroupMk =
      ordinaryCharacter a ha hodd heven hsq v.classGroupMk := by
  change ordinaryCharacter a ha hodd heven hsq
    (factorClassGroupEquiv_K28 (ofK28 v).classGroupMk) = _
  rw [factorClassGroupEquiv_transport]

lemma factorCharacter_smallPlaces (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val))
    (v : HeightOneSpectrum FactorIntegers) (hv : v ∈ smallPlaces) :
    factorCharacter a ha hodd heven hsq v.classGroupMk = 1 := by
  let w := factorHeightOneSpectrumEquiv_K28 v
  have hw : w ∈ smallKPlaces := ⟨v, hv, rfl⟩
  have hv' : v = ofK28 w := by
    change v = factorHeightOneSpectrumEquiv_K28.symm
      (factorHeightOneSpectrumEquiv_K28 v)
    exact (factorHeightOneSpectrumEquiv_K28.symm_apply_apply v).symm
  rw [hv', factorCharacter_apply_ofK28]
  change (quadClassCharacter smallKPlaces a ha hodd heven hsq) w.classGroupMk = 1
  rw [quadClassCharacter, quadraticClassCharacter_classGroupMk,
    quadraticIdeleCharacter_eq_one_iff, New.artinMap_locIdele]
  exact (New.hilbertSymbol_eq_one_iff w a (New.uniformizer w)).1
    (New.hilbertSymbol_eq_one_of_isSquare_loc (hsq w hw))

/-- A certified Kummer element gives a character on the actual retained localization. -/
noncomputable def localizedCharacter (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)) :
    ClassGroup (smallPlaces.integer FactorField) →* Multiplicative (ZMod 2) :=
  descendExtended smallPlaces (factorCharacter a ha hodd heven hsq)
    (factorCharacter_smallPlaces a ha hodd heven hsq)

/-- The requested additive functional on the real localized class group modulo two. -/
noncomputable def kummerFunctional (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)) :
    (Additive (ClassGroup (smallPlaces.integer FactorField))) ⧸
      (TwoRankQuotient.twoMap
        (Additive (ClassGroup (smallPlaces.integer FactorField)))).range →ₗ[ZMod 2] ZMod 2 :=
  localizedClassGroupFunctional (K := FactorField) (localizedCharacter a ha hodd heven hsq)

lemma kummerFunctional_largeRamifiedClass_raw (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)) (i : Fin 3) :
    kummerFunctional a ha hodd heven hsq (largeRamifiedClass i) =
      Multiplicative.toAdd
        (localizedCharacter a ha hodd heven hsq
          (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
            (vr i).classGroupMk)) := by
  unfold kummerFunctional localizedClassGroupFunctional largeRamifiedClass
  rw [Elkies28.classGroupFunctional_modTwoQuot]
  apply congrArg (fun x : Multiplicative (ZMod 2) => Multiplicative.toAdd x)
  rw [classGroupChar_fractionalIdealCharacter]

lemma kummerFunctional_largeRamifiedClass (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)) (i : Fin 3) :
    kummerFunctional a ha hodd heven hsq (largeRamifiedClass i) =
      Multiplicative.toAdd
        (factorCharacter a ha hodd heven hsq (vr i).classGroupMk) := by
  rw [kummerFunctional_largeRamifiedClass_raw]
  rw [localizedCharacter, descendExtended_extendedHom]

#print sig kummerFunctional
#print sig kummerFunctional_largeRamifiedClass
#print sig kummerFunctional_largeRamifiedClass_raw
#print axioms kummerFunctional
#print axioms kummerFunctional_largeRamifiedClass
#print axioms kummerFunctional_largeRamifiedClass_raw

end

end Elkies28.K28ActualKummerCharacter
