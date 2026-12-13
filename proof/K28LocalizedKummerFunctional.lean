import K28LocalizedKummerObstruction
import K28OrdinaryKummerRecovery
import K28Audit.AxiomCheck

/-!
# The localized functional attached to a genuine Kummer character

The ordinary CFT/Kummer comparison is transported through the actual
`ordinaryToSmall` extension and the normalized-factor class-group equivalence.
No retained-prime generation, evaluation-kernel triviality, matrix relation, or
rank hypothesis is used.  Kernel membership appears only as an input to the
final existence theorem, and as an explicit conclusion equivalent to retained
local squareness elsewhere.
-/

open scoped NumberField Classical
open New NumberField IsDedekindDomain K28Backward
open Elkies28.K28OrdinaryPresentation Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedObstruction Elkies28.KummerArtinBridge
open Elkies28.FactorRingTransport Elkies28.LargeRamifiedFactorCover

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option Elab.async false

noncomputable section

namespace Elkies28.K28LocalizedKummerFunctional

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- The earlier localized obstruction character is exactly the canonical lift of
its underlying ordinary `ZMod 2` class character. -/
lemma quadraticLift_ordinaryPullbackClassCharacter (χ : Character) :
    K28Backward.quadraticLift (ordinaryPullbackClassCharacter χ) =
      ordinaryQuadraticCharacter χ := by
  ext c
  rfl

/-- The ordinary CFT comparison identifies a localized obstruction character
with the forward Kummer character on every ordinary ideal class. -/
theorem ordinaryPullbackClassCharacter_eq_ordinaryCharacter
    (χ : Character) (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val))
    (hgal : galoisQZOfClassCharacter (ordinaryQuadraticCharacter χ) =
      New.quadQZChar a) :
    ordinaryPullbackClassCharacter χ =
      Elkies28.K28ActualKummerCharacter.ordinaryCharacter a ha hodd heven hsq := by
  apply K28Backward.eq_quadClassCharacter_of_galoisQZOfClassCharacter_quadraticLift_eq
    Elkies28.K28ActualKummerCharacter.smallKPlaces a ha hodd heven hsq
  rw [quadraticLift_ordinaryPullbackClassCharacter]
  exact hgal

/-- Exact evaluation of the actual localized Kummer functional after pulling an
ordinary class through the genuine localization map and reducing modulo two. -/
lemma kummerFunctional_modTwoQuot_ordinaryToSmall
    (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val))
    (z : Additive (ClassGroup (𝓞 K28Cubic.K))) :
    Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq
        (Elkies28.ClassRankMatrix.modTwoQuot _ (ordinaryToSmall z)) =
      Multiplicative.toAdd
        (Elkies28.K28ActualKummerCharacter.ordinaryCharacter a ha hodd heven hsq
          (Additive.toMul z)) := by
  change Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq
    (Elkies28.ClassRankMatrix.modTwoQuot _ (Additive.ofMul
      (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
        (factorClassGroupEquiv_K28.symm (Additive.toMul z))))) = _
  rw [Elkies28.K28ActualKummerCharacter.kummerFunctional,
    localizedClassGroupFunctional_modTwoQuot]
  change Multiplicative.toAdd
    (Elkies28.K28ActualKummerCharacter.localizedCharacter a ha hodd heven hsq
      (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
        (factorClassGroupEquiv_K28.symm (Additive.toMul z)))) = _
  rw [Elkies28.K28ActualKummerCharacter.localizedCharacter,
    descendExtended_extendedHom]
  change Multiplicative.toAdd
    (Elkies28.K28ActualKummerCharacter.ordinaryCharacter a ha hodd heven hsq
      (factorClassGroupEquiv_K28
        (factorClassGroupEquiv_K28.symm (Additive.toMul z)))) = _
  rw [MulEquiv.apply_symm_apply]

/-- A genuine Kummer representative of the localized obstruction character
recovers the entire functional, not merely its retained coordinates. -/
theorem kummerFunctional_eq_of_galoisQZOfClassCharacter_eq
    (χ : Character) (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val))
    (hgal : galoisQZOfClassCharacter (ordinaryQuadraticCharacter χ) =
      New.quadQZChar a) :
    Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq = χ := by
  have hclass := ordinaryPullbackClassCharacter_eq_ordinaryCharacter
    χ a ha hodd heven hsq hgal
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective
    (TwoRankQuotient.twoMap
      (Additive (ClassGroup (smallPlaces.integer FactorField)))).range x
  obtain ⟨z, rfl⟩ := ordinaryToSmall_surjective y
  change Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq
    (Elkies28.ClassRankMatrix.modTwoQuot _ (ordinaryToSmall z)) =
    χ (Elkies28.ClassRankMatrix.modTwoQuot _ (ordinaryToSmall z))
  rw [kummerFunctional_modTwoQuot_ordinaryToSmall]
  change Multiplicative.toAdd
    (Elkies28.K28ActualKummerCharacter.ordinaryCharacter a ha hodd heven hsq
      (Additive.toMul z)) =
    Multiplicative.toAdd (ordinaryPullbackClassCharacter χ (Additive.toMul z))
  rw [hclass]

/-- Retained coordinates of the actual Kummer functional are exactly the values
of its ordinary class character on the retained prime classes. -/
lemma characterEvaluation_kummerFunctional
    (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val))
    (j : Fin 92638) :
    characterEvaluation
        (Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq) j =
      Multiplicative.toAdd
        (Elkies28.K28ActualKummerCharacter.ordinaryCharacter a ha hodd heven hsq
          (ordinaryPrime j).classGroupMk) := by
  exact kummerFunctional_modTwoQuot_ordinaryToSmall a ha hodd heven hsq (ordinaryClass j)

/-- At a retained prime, triviality of the ordinary Kummer class character is
exactly local squareness.  The odd uniformizer converse is used outside the
small support; inside the support, `hsq` already supplies local squareness. -/
theorem ordinaryCharacter_ordinaryPrime_eq_one_iff_isSquare
    (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val))
    (j : Fin 92638) :
    Elkies28.K28ActualKummerCharacter.ordinaryCharacter a ha hodd heven hsq
        (ordinaryPrime j).classGroupMk = 1 ↔
      IsSquare (algebraMap K28Cubic.K
        (New.LocField (ordinaryPrime j)) a.val) := by
  constructor
  · intro hone
    by_cases hj : ordinaryPrime j ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces
    · exact hsq _ hj
    · apply (New.hilbertSymbol_uniformizer_eq_one_iff (hodd _ hj) (heven _ hj)).1
      change quadClassCharacter Elkies28.K28ActualKummerCharacter.smallKPlaces
        a ha hodd heven hsq (ordinaryPrime j).classGroupMk = 1 at hone
      rw [quadClassCharacter, quadraticClassCharacter_classGroupMk] at hone
      rw [New.hilbertSymbol_eq_one_iff, ← New.artinMap_locIdele,
        ← quadraticIdeleCharacter_eq_one_iff]
      exact hone
  · intro hj
    change quadClassCharacter Elkies28.K28ActualKummerCharacter.smallKPlaces
      a ha hodd heven hsq (ordinaryPrime j).classGroupMk = 1
    rw [quadClassCharacter, quadraticClassCharacter_classGroupMk,
      quadraticIdeleCharacter_eq_one_iff, New.artinMap_locIdele]
    exact (New.hilbertSymbol_eq_one_iff (ordinaryPrime j) a
      (New.uniformizer (ordinaryPrime j))).1
      (New.hilbertSymbol_eq_one_of_isSquare_loc hj)

/-- A retained coordinate vanishes exactly when the radicand is a local square
at that genuine retained prime. -/
theorem characterEvaluation_kummerFunctional_eq_zero_iff
    (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val))
    (j : Fin 92638) :
    characterEvaluation
        (Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq) j = 0 ↔
      IsSquare (algebraMap K28Cubic.K
        (New.LocField (ordinaryPrime j)) a.val) := by
  rw [characterEvaluation_kummerFunctional]
  constructor
  · intro hzero
    apply (ordinaryCharacter_ordinaryPrime_eq_one_iff_isSquare
      a ha hodd heven hsq j).1
    apply Multiplicative.toAdd.injective
    exact hzero
  · intro hj
    rw [(ordinaryCharacter_ordinaryPrime_eq_one_iff_isSquare
      a ha hodd heven hsq j).2 hj]
    rfl

/-- The supported Kummer functional belongs to the retained evaluation kernel
iff the radicand is locally square at every retained ordinary prime. -/
theorem kummerFunctional_mem_ker_characterEvaluation_iff
    (a : K28Cubic.Kˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
    (heven : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      Even (v.valuation K28Cubic.K a.val).log)
    (hsq : ∀ v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)) :
    Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq ∈
        LinearMap.ker characterEvaluation ↔
      ∀ j : Fin 92638, IsSquare (algebraMap K28Cubic.K
        (New.LocField (ordinaryPrime j)) a.val) := by
  constructor
  · intro hker j
    apply (characterEvaluation_kummerFunctional_eq_zero_iff
      a ha hodd heven hsq j).1
    have hzero : characterEvaluation
      (Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq) = 0 := hker
    exact congrFun hzero j
  · intro hsquares
    change characterEvaluation
      (Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq) = 0
    funext j
    exact (characterEvaluation_kummerFunctional_eq_zero_iff
      a ha hodd heven hsq j).2 (hsquares j)

/-- Every nonzero localized evaluation-kernel character has a genuine Kummer
radicand whose supported functional is that same character.  This packages the
existing radical construction without asserting that the kernel is zero. -/
theorem exists_kummerFunctional_of_mem_ker
    (χ : Character) (hχ : χ ≠ 0)
    (hχker : χ ∈ LinearMap.ker characterEvaluation) :
    ∃ (a : K28Cubic.Kˣ) (ha : New.IsTotallyPositive a.val)
      (hodd : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
        (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
      (heven : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
        Even (v.valuation K28Cubic.K a.val).log)
      (hsq : ∀ v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces,
        IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)),
      Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq = χ ∧
      Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq ≠ 0 ∧
      Elkies28.K28ActualKummerCharacter.kummerFunctional a ha hodd heven hsq ∈
        LinearMap.ker characterEvaluation := by
  let κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ :=
    ordinaryQuadraticCharacter χ
  obtain ⟨α, a, hα, hαtop⟩ := K28Backward.exists_kummer_radical_of_nontrivial κ
    (ordinaryQuadraticCharacter_sq χ) (ordinaryQuadraticCharacter_ne_one hχ)
  have hgal : galoisQZOfClassCharacter κ = New.quadQZChar a :=
    K28Backward.galoisQZOfClassCharacter_eq_quadQZChar
      (ordinaryQuadraticCharacter_sq χ) hα hαtop
  have ha : New.IsTotallyPositive a.val :=
    K28Backward.isTotallyPositive_of_classCharacter
      (ordinaryQuadraticCharacter_sq χ) hα hαtop
  have hodd : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal := fun v hv =>
    Elkies28.K28ActualKummerCharacter.two_notMem_of_notMem_smallKPlaces v hv
  have heven : ∀ v ∉ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      Even (v.valuation K28Cubic.K a.val).log := fun v hv =>
    K28Backward.even_valuation_of_classCharacter (ordinaryQuadraticCharacter_sq χ) hα hαtop
      (Elkies28.K28ActualKummerCharacter.two_notMem_of_notMem_smallKPlaces v hv)
  have hsq : ∀ v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val) := fun v hv =>
    K28Backward.isSquare_loc_of_classCharacter_prime_trivial_unrestricted
      (ordinaryQuadraticCharacter_sq χ) hα hαtop
      (ordinaryQuadraticCharacter_smallPlaces χ v hv)
  have hretained : ∀ j : Fin 92638, IsSquare (algebraMap K28Cubic.K
      (New.LocField (ordinaryPrime j)) a.val) := fun j =>
    K28Backward.isSquare_loc_of_classCharacter_prime_trivial_unrestricted
      (ordinaryQuadraticCharacter_sq χ) hα hαtop
      (ordinaryQuadraticCharacter_ordinaryPrime χ hχker j)
  have hgalχ : galoisQZOfClassCharacter (ordinaryQuadraticCharacter χ) =
      New.quadQZChar a := hgal
  have hfun := kummerFunctional_eq_of_galoisQZOfClassCharacter_eq
    χ a ha hodd heven hsq hgalχ
  refine ⟨a, ha, hodd, heven, hsq, hfun, ?_, ?_⟩
  · rw [hfun]
    exact hχ
  · exact (kummerFunctional_mem_ker_characterEvaluation_iff
      a ha hodd heven hsq).2 hretained

#print sig quadraticLift_ordinaryPullbackClassCharacter
#print sig ordinaryPullbackClassCharacter_eq_ordinaryCharacter
#print sig kummerFunctional_modTwoQuot_ordinaryToSmall
#print sig kummerFunctional_eq_of_galoisQZOfClassCharacter_eq
#print sig characterEvaluation_kummerFunctional
#print sig ordinaryCharacter_ordinaryPrime_eq_one_iff_isSquare
#print sig characterEvaluation_kummerFunctional_eq_zero_iff
#print sig kummerFunctional_mem_ker_characterEvaluation_iff
#print sig exists_kummerFunctional_of_mem_ker

assert_axioms_only quadraticLift_ordinaryPullbackClassCharacter
assert_axioms_only ordinaryPullbackClassCharacter_eq_ordinaryCharacter
assert_axioms_only kummerFunctional_modTwoQuot_ordinaryToSmall
assert_axioms_only kummerFunctional_eq_of_galoisQZOfClassCharacter_eq
assert_axioms_only characterEvaluation_kummerFunctional
assert_axioms_only ordinaryCharacter_ordinaryPrime_eq_one_iff_isSquare
assert_axioms_only characterEvaluation_kummerFunctional_eq_zero_iff
assert_axioms_only kummerFunctional_mem_ker_characterEvaluation_iff
assert_axioms_only exists_kummerFunctional_of_mem_ker

end Elkies28.K28LocalizedKummerFunctional
