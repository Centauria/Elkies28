import K28LocalizedTwoRowRelations
import K28SmallPlaceOdd
import Lib.General.Groups.ProfiniteCharacters
import K28Audit.AxiomCheck

/-!
# An ordinary quadratic obstruction from a nonzero localized kernel character

The map `ordinaryToSmall` is the actual inclusion-induced class-group extension
through the verified normalized-factor/K28 equivalence.  Pulling back a
character on the ordinary K28 class group.  We use only surjectivity of ordinary
class-group extension and the quotient map to obtain nontriviality; no factor-base
generation, integral-kernel completeness, or ordinary rank assertion is input.

The actual `smallKPlaces` family is by definition the image of `smallPlaces`
under the verified prime equivalence.  Thus the ordinary pulled-back functional
vanishes on all of them.  If the character belongs to the literal kernel of
`characterEvaluation`, the corresponding `New.QZ`-valued quadratic class
character is also trivial at every actual retained `ordinaryPrime`.  No claim that
such a kernel character is absent, that the kernel is zero, or that a Kummer
radicand exists is made here.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option Elab.async false

open NumberField IsDedekindDomain

namespace Elkies28.K28LocalizedObstruction

noncomputable section

open Elkies28.FactorRingTransport Elkies28.LargeRamifiedFactorCover
open Elkies28.K28OrdinaryPresentation Elkies28.K28LocalizedMod2Characters
open Elkies28.ClassRankMatrix

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- Pull back an actual localized character through localization and reduction
modulo squares. -/
noncomputable def ordinaryPullbackFunctional (χ : Character) :
    Additive (ClassGroup (𝓞 K28Cubic.K)) →+ ZMod 2 :=
  χ.toAddMonoidHom.comp ((modTwoQuot _).comp ordinaryToSmall)

/-- The same pullback into the multiplicative type of the two-element field. -/
noncomputable def ordinaryPullbackClassCharacter (χ : Character) :
    ClassGroup (𝓞 K28Cubic.K) →* Multiplicative (ZMod 2) :=
  (ordinaryPullbackFunctional χ).toMultiplicativeRight

@[simp] theorem ordinaryPullbackFunctional_apply (χ : Character)
    (x : Additive (ClassGroup (𝓞 K28Cubic.K))) :
    ordinaryPullbackFunctional χ x = χ (modTwoQuot _ (ordinaryToSmall x)) := rfl

/-- This is surjectivity of the genuine extension, not a statement that
`ordinaryPi` spans the ordinary K28 class group. -/
theorem ordinaryPullbackFunctional_ne_zero {χ : Character} (hχ : χ ≠ 0) :
    ordinaryPullbackFunctional χ ≠ 0 := by
  intro hf
  apply hχ
  ext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective
    (TwoRankQuotient.twoMap
      (Additive (ClassGroup (smallPlaces.integer FactorField)))).range x
  obtain ⟨z, rfl⟩ := ordinaryToSmall_surjective y
  have hz := congrFun (congrArg DFunLike.coe hf) z
  change χ (modTwoQuot _ (ordinaryToSmall z)) = 0 at hz
  exact hz

theorem ordinaryPullbackClassCharacter_ne_one {χ : Character} (hχ : χ ≠ 0) :
    ordinaryPullbackClassCharacter χ ≠ 1 := by
  intro h
  apply ordinaryPullbackFunctional_ne_zero hχ
  ext z
  have hz := congrArg
    (fun κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative (ZMod 2) =>
      (κ (Additive.toMul z)).toAdd) h
  exact hz

/-- Exact dictionary of the two distinct, transported prime types. -/
theorem smallKPlaces_iff_factor_smallPlaces
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces ↔
      factorHeightOneSpectrumEquiv_K28.symm v ∈ smallPlaces := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro hw
    exact ⟨factorHeightOneSpectrumEquiv_K28.symm v, hw,
      factorHeightOneSpectrumEquiv_K28.apply_symm_apply v⟩

/-- Every actual K28 small place is killed by the genuine localized class
quotient, without enumerating rational fibres or making a height-one guess. -/
theorem ordinaryPullbackFunctional_smallPlaces (χ : Character)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces) :
    ordinaryPullbackFunctional χ (Additive.ofMul v.classGroupMk) = 0 := by
  exact Elkies28.K28LocalizedTwoRowRelations.character_eq_zero_of_smallPlace χ v
    ((smallKPlaces_iff_factor_smallPlaces v).mp hv)

theorem ordinaryPullbackClassCharacter_smallPlaces (χ : Character)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces) :
    ordinaryPullbackClassCharacter χ v.classGroupMk = 1 := by
  apply Multiplicative.toAdd.injective
  exact ordinaryPullbackFunctional_smallPlaces χ v hv

/-- The pullback reconstructs precisely `Phi(χ)` on every one of the real
retained primes, rather than a numeric surrogate. -/
@[simp] theorem ordinaryPullbackClassCharacter_evaluation (χ : Character)
    (j : Fin 92638) :
    Multiplicative.toAdd
      (ordinaryPullbackClassCharacter χ (ordinaryPrime j).classGroupMk) =
    characterEvaluation χ j := rfl

/-- The standard injective embedding `ZMod 2 → ℚ/ℤ` gives the multiplicative
quadratic class character for the backward class-field dictionary. -/
noncomputable def ordinaryQuadraticCharacter (χ : Character) :
    ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ :=
  ((New.QZ.ofZMod 2).comp (ordinaryPullbackFunctional χ)).toMultiplicativeRight

@[simp] theorem ordinaryQuadraticCharacter_apply (χ : Character)
    (c : ClassGroup (𝓞 K28Cubic.K)) :
    ordinaryQuadraticCharacter χ c =
      Multiplicative.ofAdd (New.QZ.ofZMod 2
        (ordinaryPullbackFunctional χ (Additive.ofMul c))) := rfl

theorem ordinaryQuadraticCharacter_sq (χ : Character) :
    ordinaryQuadraticCharacter χ ^ (2 : ℕ) = 1 := by
  ext c
  apply Multiplicative.toAdd.injective
  simp only [MonoidHom.pow_apply, pow_two, ordinaryQuadraticCharacter_apply]
  change New.QZ.ofZMod 2 (ordinaryPullbackFunctional χ (Additive.ofMul c)) +
    New.QZ.ofZMod 2 (ordinaryPullbackFunctional χ (Additive.ofMul c)) = 0
  rw [← map_add]
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [h, map_zero]

theorem ordinaryQuadraticCharacter_ne_one {χ : Character} (hχ : χ ≠ 0) :
    ordinaryQuadraticCharacter χ ≠ 1 := by
  intro h
  apply ordinaryPullbackFunctional_ne_zero hχ
  refine AddMonoidHom.ext fun a ↦ ?_
  apply New.QZ.ofZMod_injective (n := 2)
  have ha := congrArg
    (fun κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ ↦
      (κ (Additive.toMul a)).toAdd) h
  simpa [ordinaryQuadraticCharacter_apply] using ha

theorem ordinaryQuadraticCharacter_eq_one {χ : Character}
    {c : ClassGroup (𝓞 K28Cubic.K)}
    (hc : ordinaryPullbackFunctional χ (Additive.ofMul c) = 0) :
    ordinaryQuadraticCharacter χ c = 1 := by
  apply Multiplicative.toAdd.injective
  simp [hc]

theorem ordinaryQuadraticCharacter_smallPlaces (χ : Character)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces) :
    ordinaryQuadraticCharacter χ v.classGroupMk = 1 :=
  ordinaryQuadraticCharacter_eq_one (ordinaryPullbackFunctional_smallPlaces χ v hv)

theorem ordinaryPullbackFunctional_zero_of_mem_ker
    (χ : Character) (hχker : χ ∈ LinearMap.ker characterEvaluation)
    (j : Fin 92638) : ordinaryPullbackFunctional χ (ordinaryClass j) = 0 := by
  change characterEvaluation χ j = 0
  have h : characterEvaluation χ = 0 := hχker
  exact congrFun h j

/-- A kernel character yields a quadratic ordinary class character split at the
entire retained ordinary prime family. -/
theorem ordinaryQuadraticCharacter_ordinaryPrime
    (χ : Character) (hχker : χ ∈ LinearMap.ker characterEvaluation)
    (j : Fin 92638) : ordinaryQuadraticCharacter χ (ordinaryPrime j).classGroupMk = 1 :=
  ordinaryQuadraticCharacter_eq_one (ordinaryPullbackFunctional_zero_of_mem_ker χ hχker j)

/-- The complete genuine ordinary obstruction attached to any nonzero element of
`LinearMap.ker characterEvaluation`.  The kernel membership remains an input. -/
theorem exists_ordinary_quadratic_obstructor_of_mem_ker
    (χ : Character) (hχ : χ ≠ 0) (hχker : χ ∈ LinearMap.ker characterEvaluation) :
    ∃ κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ,
      κ ^ (2 : ℕ) = 1 ∧ κ ≠ 1 ∧
      (∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
        v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces → κ v.classGroupMk = 1) ∧
      ∀ j : Fin 92638, κ (ordinaryPrime j).classGroupMk = 1 :=
  ⟨ordinaryQuadraticCharacter χ, ordinaryQuadraticCharacter_sq χ,
    ordinaryQuadraticCharacter_ne_one hχ, ordinaryQuadraticCharacter_smallPlaces χ,
    ordinaryQuadraticCharacter_ordinaryPrime χ hχker⟩

end

end Elkies28.K28LocalizedObstruction

#print sig Elkies28.K28LocalizedObstruction.ordinaryPullbackClassCharacter_ne_one
#print sig Elkies28.K28LocalizedObstruction.ordinaryPullbackClassCharacter_smallPlaces
#print sig Elkies28.K28LocalizedObstruction.ordinaryPullbackClassCharacter_evaluation
#print sig Elkies28.K28LocalizedObstruction.exists_ordinary_quadratic_obstructor_of_mem_ker

assert_axioms_only Elkies28.K28LocalizedObstruction.ordinaryPullbackFunctional_ne_zero
assert_axioms_only Elkies28.K28LocalizedObstruction.ordinaryPullbackClassCharacter_ne_one
assert_axioms_only Elkies28.K28LocalizedObstruction.smallKPlaces_iff_factor_smallPlaces
assert_axioms_only Elkies28.K28LocalizedObstruction.ordinaryPullbackClassCharacter_smallPlaces
assert_axioms_only Elkies28.K28LocalizedObstruction.ordinaryPullbackClassCharacter_evaluation
assert_axioms_only Elkies28.K28LocalizedObstruction.ordinaryQuadraticCharacter_sq
assert_axioms_only Elkies28.K28LocalizedObstruction.ordinaryQuadraticCharacter_ne_one
assert_axioms_only Elkies28.K28LocalizedObstruction.ordinaryQuadraticCharacter_smallPlaces
assert_axioms_only Elkies28.K28LocalizedObstruction.ordinaryQuadraticCharacter_ordinaryPrime
assert_axioms_only Elkies28.K28LocalizedObstruction.exists_ordinary_quadratic_obstructor_of_mem_ker
