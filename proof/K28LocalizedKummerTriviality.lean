import K28LocalizedKummerFunctional
import K28OrdinaryKummerRecovery
import K28Audit.AxiomCheck

/-!
# Global square criteria for localized Kummer functionals

This is a genuine CFT/Kummer theorem, not a generation assumption.  It identifies
vanishing of the supported functional with global squareness, using the whole
ordinary recovery theorem.  The remaining evaluation-kernel problem is therefore
stated as a local-splitting versus global-square problem.  No solution of that
arithmetic problem is asserted here.
-/

open scoped NumberField Classical
open New NumberField IsDedekindDomain K28Backward
open Elkies28.K28OrdinaryPresentation Elkies28.K28LocalizedMod2Characters
open Elkies28.K28ActualKummerCharacter
open Elkies28.K28LocalizedKummerFunctional
open Elkies28.FactorRingTransport Elkies28.LargeRamifiedFactorCover

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option Elab.async false

noncomputable section

namespace Elkies28.K28LocalizedKummerTriviality

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

variable (a : K28Cubic.Kˣ)
variable (ha : New.IsTotallyPositive a.val)
variable (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
variable (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
variable (hsq : ∀ v ∈ smallKPlaces,
  IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val))

private theorem galoisQZOfClassCharacter_one :
    galoisQZOfClassCharacter
      (1 : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) = 0 := by
  ext g
  change (galoisQZOfClassCharacter (K := K28Cubic.K)
    (1 : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
      Gal(New.Ω / K28Cubic.K) → New.QZ) g = 0
  obtain ⟨x, hx⟩ := New.artinMap_surjective Gal(New.Ω / K28Cubic.K)
    (g : TopologicalAbelianization Gal(New.Ω / K28Cubic.K))
  rw [galoisQZOfClassCharacter_apply _ x g hx]
  rfl

private theorem ordinaryKummerClassCharacter_one :
    K28Backward.quadraticLift
      (1 : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative (ZMod 2)) = 1 := by
  ext c
  simp [K28Backward.quadraticLift_apply]

theorem ordinaryKummerClassCharacter_eq_one_iff_ordinaryCharacter :
    K28Backward.ordinaryKummerClassCharacter smallKPlaces a ha hodd heven hsq = 1 ↔
      ordinaryCharacter a ha hodd heven hsq = 1 := by
  constructor
  · intro hk
    unfold ordinaryCharacter
    apply K28Backward.quadraticLift_injective (C := ClassGroup (𝓞 K28Cubic.K))
    unfold K28Backward.ordinaryKummerClassCharacter at hk
    rw [ordinaryKummerClassCharacter_one]
    exact hk
  · intro hc
    unfold K28Backward.ordinaryKummerClassCharacter
    rw [← ordinaryKummerClassCharacter_one]
    have hraw : Elkies28.KummerArtinBridge.quadClassCharacter
        smallKPlaces a ha hodd heven hsq = 1 := by
      simpa only [ordinaryCharacter] using hc
    exact congrArg (fun κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative (ZMod 2) =>
      K28Backward.quadraticLift κ) hraw

/-- The underlying ordinary `F₂` class character is trivial exactly when its
Kummer radicand is a square in the original field. -/
theorem ordinaryCharacter_eq_one_iff_isSquare :
    ordinaryCharacter a ha hodd heven hsq = 1 ↔ IsSquare a := by
  have hgal := K28Backward.galoisQZOfClassCharacter_ordinaryKummerClassCharacter
    smallKPlaces a ha hodd heven hsq
  calc
    ordinaryCharacter a ha hodd heven hsq = 1 ↔
        K28Backward.ordinaryKummerClassCharacter
          smallKPlaces a ha hodd heven hsq = 1 :=
      (ordinaryKummerClassCharacter_eq_one_iff_ordinaryCharacter a ha hodd heven hsq).symm
    _ ↔ galoisQZOfClassCharacter (K28Backward.ordinaryKummerClassCharacter
          smallKPlaces a ha hodd heven hsq) =
        galoisQZOfClassCharacter
          (1 : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :=
      (K28Backward.galoisQZOfClassCharacter_injective (K := K28Cubic.K)).eq_iff.symm
    _ ↔ New.quadQZChar a = 0 := by rw [hgal, galoisQZOfClassCharacter_one]
    _ ↔ IsSquare a := New.quadQZChar_eq_zero_iff_isSquare a

/-- Vanishing of the actual supported localized functional is equivalent to
vanishing of the ordinary class character on the full ordinary class group. -/
theorem kummerFunctional_eq_zero_iff_ordinaryCharacter :
    kummerFunctional a ha hodd heven hsq = 0 ↔
      ordinaryCharacter a ha hodd heven hsq = 1 := by
  constructor
  · intro h
    ext c
    have hz := kummerFunctional_modTwoQuot_ordinaryToSmall
      a ha hodd heven hsq (Additive.ofMul c)
    rw [h] at hz
    simpa using hz.symm
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective
      (TwoRankQuotient.twoMap
        (Additive (ClassGroup (smallPlaces.integer FactorField)))).range x
    obtain ⟨z, rfl⟩ := ordinaryToSmall_surjective y
    change kummerFunctional a ha hodd heven hsq
      (ClassRankMatrix.modTwoQuot _ (ordinaryToSmall z)) = 0
    rw [kummerFunctional_modTwoQuot_ordinaryToSmall, h]
    rfl

/-- A supported Kummer functional vanishes exactly when its radicand is globally
square.  This is a theorem independent of any retained-prime generation input. -/
theorem kummerFunctional_eq_zero_iff_isSquare :
    kummerFunctional a ha hodd heven hsq = 0 ↔ IsSquare a := by
  rw [kummerFunctional_eq_zero_iff_ordinaryCharacter,
    ordinaryCharacter_eq_one_iff_isSquare]

/-- Remaining precise global obstruction in this route: the retained evaluation
kernel is trivial exactly when every supported radicand which splits locally at
all retained ordinary primes is already a global square. -/
theorem characterEvaluation_ker_eq_bot_iff_kummer_local_global :
    LinearMap.ker characterEvaluation = ⊥ ↔
      ∀ (a : K28Cubic.Kˣ) (ha : New.IsTotallyPositive a.val)
        (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
        (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
        (hsq : ∀ v ∈ smallKPlaces,
          IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)),
        (∀ j : Fin 92638, IsSquare (algebraMap K28Cubic.K
          (New.LocField (ordinaryPrime j)) a.val)) → IsSquare a := by
  constructor
  · intro hk a ha hodd heven hsq hret
    have hmem := (kummerFunctional_mem_ker_characterEvaluation_iff
      a ha hodd heven hsq).2 hret
    rw [hk] at hmem
    have hz : kummerFunctional a ha hodd heven hsq = 0 := hmem
    exact (kummerFunctional_eq_zero_iff_isSquare a ha hodd heven hsq).1 hz
  · intro hall
    apply (Submodule.eq_bot_iff _).2
    intro χ hχ
    by_contra hne
    obtain ⟨a, ha, hodd, heven, hsq, hfun, hnon, hmem⟩ :=
      exists_kummerFunctional_of_mem_ker χ hne hχ
    apply hnon
    rw [kummerFunctional_eq_zero_iff_isSquare]
    apply hall a ha hodd heven hsq
    exact (kummerFunctional_mem_ker_characterEvaluation_iff
      a ha hodd heven hsq).1 hmem

#print sig ordinaryKummerClassCharacter_eq_one_iff_ordinaryCharacter
#print sig ordinaryCharacter_eq_one_iff_isSquare
#print sig kummerFunctional_eq_zero_iff_ordinaryCharacter
#print sig kummerFunctional_eq_zero_iff_isSquare
#print sig characterEvaluation_ker_eq_bot_iff_kummer_local_global
assert_axioms_only ordinaryKummerClassCharacter_eq_one_iff_ordinaryCharacter
assert_axioms_only ordinaryCharacter_eq_one_iff_isSquare
assert_axioms_only kummerFunctional_eq_zero_iff_ordinaryCharacter
assert_axioms_only kummerFunctional_eq_zero_iff_isSquare
assert_axioms_only characterEvaluation_ker_eq_bot_iff_kummer_local_global

end Elkies28.K28LocalizedKummerTriviality

end
