import K28LocalizationCompatibility
import K28OrdinaryPresentation
import K28RightKernelBounds

set_option maxRecDepth 1000000

/-!
# Characters evaluated on the genuine small-localized K28 prime classes

This module contains no generation, principal-relation, or character-injectivity
assertion.  In particular `ordinaryPi` is used only as a linear-combination map.
The K28 ordinary class group is connected to the normalized-factor localization
by the already constructed ring equivalence.  Every `ordinaryPi` relation is
kept as a separate hypothesis, so partially verified rows can be consumed one
at a time.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28LocalizedMod2Characters

open Elkies28.FactorRingTransport
open Elkies28.LargeRamifiedFactorCover
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28TwoLocal

noncomputable section

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The actual small-localized square-class space (`V0`). -/
abbrev ModTwoClassGroup :=
  (Additive (ClassGroup (smallPlaces.integer FactorField))) ⧸
    (TwoRankQuotient.twoMap
      (Additive (ClassGroup (smallPlaces.integer FactorField)))).range

/-- The genuine F2-linear dual of the genuine small-localized square classes. -/
abbrev Character := Module.Dual (ZMod 2) ModTwoClassGroup

/-- The actual extension from K28 ordinary classes to small-localized classes.
The inverse class-group equivalence is induced by the inverse ring equivalence,
so this is not a new arithmetic identification. -/
noncomputable def ordinaryToSmall :
    Additive (ClassGroup (𝓞 K28Cubic.K)) →+
      Additive (ClassGroup (smallPlaces.integer FactorField)) :=
  (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)).toAdditive.comp
    factorClassGroupEquiv_K28.symm.toAdditive

@[simp] theorem ordinaryToSmall_classGroupMk (c : ClassGroup (𝓞 K28Cubic.K)) :
    ordinaryToSmall (Additive.ofMul c) = Additive.ofMul
      (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
        (factorClassGroupEquiv_K28.symm c)) := rfl

/-- Extension is surjective on ordinary class groups, without any factor-base
or integral-kernel completeness assumption. -/
theorem ordinaryToSmall_surjective : Function.Surjective ordinaryToSmall := by
  intro x
  obtain ⟨c, hc⟩ := IsDedekindDomain.SInteger.extendedHom_surjective FactorField smallPlaces
    (Additive.toMul x)
  refine ⟨Additive.ofMul (factorClassGroupEquiv_K28 c), ?_⟩
  change ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
    (factorClassGroupEquiv_K28.symm (factorClassGroupEquiv_K28 c)) = Additive.toMul x
  rw [MulEquiv.symm_apply_apply]
  exact hc

/-- The literal small-localized classes of the retained ordinary prime family. -/
noncomputable def localizedModTwo (j : Fin 92638) : ModTwoClassGroup :=
  Elkies28.ClassRankMatrix.modTwoQuot _
    (ordinaryToSmall (ordinaryClass j))

/-- Evaluation at `localizedModTwo prime class` in every one of the 92638
coordinates, packaged as an F2-linear map on the true character space. -/
noncomputable def characterEvaluation :
    Character →ₗ[ZMod 2] (Fin 92638 → ZMod 2) :=
  { toFun := fun χ j => χ (localizedModTwo j)
    map_add' := by intros; funext; simp
    map_smul' := by intros; funext; simp }

/-- This Phi is simply a dual map; linearity in chi is not reconstructed by hand. -/
theorem characterEvaluation_apply (χ : Character) (j : Fin 92638) :
    characterEvaluation χ j = χ (localizedModTwo j) := rfl

/-- Applying a character to an integral relation, modulo two. -/
theorem character_sum_zsmul (χ : Character) (x : Fin 92638 → ℤ)
    (h : ∑ j, x j • ordinaryToSmall (ordinaryClass j) = 0) :
    ∑ j, ((x j : ZMod 2) • χ (localizedModTwo j)) = 0 := by
  have hq := congrArg
    (Elkies28.ClassRankMatrix.modTwoQuot
      (Additive (ClassGroup (smallPlaces.integer FactorField)))) h
  simp only [map_sum, map_zsmul, map_zero] at hq
  have hc := congrArg χ hq
  simp only [map_sum, map_zsmul, map_zero] at hc
  simpa only [← Int.cast_smul_eq_zsmul (ZMod 2),
    localizedModTwo] using hc

/-- One relation implies the corresponding row-times-Phi(chi) identity.
No completeness of the integer kernel is used. -/
theorem row_mulVec_characterEvaluation_of_ordinaryPi
    (χ : Character) (i : Fin 149155)
    (hi : ordinaryPi (FullData.A.row i) = 0) :
    ∑ j, Amod i j * characterEvaluation χ j = 0 := by
  have hor : ∑ j, FullData.A i j • ordinaryToSmall (ordinaryClass j) = 0 := by
    calc
      _ = ordinaryToSmall (∑ j, FullData.A i j • ordinaryClass j) := by
        apply Eq.symm
        simp only [map_zsmul, map_sum]
      _ = ordinaryToSmall (ordinaryPi (FullData.A.row i)) := by
        rw [ordinaryPi_apply]
        rfl
      _ = ordinaryToSmall 0 := by rw [hi]
      _ = 0 := map_zero ordinaryToSmall
  change (∑ j, (FullData.A i j : ZMod 2) • characterEvaluation χ j) = 0
  exact character_sum_zsmul χ (FullData.A.row i) hor

/-- Coordinate form of the preceding row identity.  Filling a single relation
therefore fills exactly one constraint; no other row is silently discharged. -/
theorem Amod_mulVec_characterEvaluation_coordinate_of_row
    (χ : Character) (i : Fin 149155)
    (hrel : ordinaryPi (FullData.A.row i) = 0) :
    Amod.mulVec (characterEvaluation χ) i = 0 := by
  exact row_mulVec_characterEvaluation_of_ordinaryPi χ i hrel

/-- All supplied relations place Phi(chi) in the literal Amod right kernel. -/
theorem characterEvaluation_mem_ker_of_rowConditions
    (χ : Character) (verified : Set (Fin 149155))
    (hrel : ∀ i ∈ verified, ordinaryPi (FullData.A.row i) = 0)
    (hall : verified = Set.univ) :
    characterEvaluation χ ∈ LinearMap.ker Amod.mulVecLin := by
  change Amod.mulVec (characterEvaluation χ) = 0
  funext i
  exact Amod_mulVec_characterEvaluation_coordinate_of_row χ i
    (hrel i (by rw [hall]; exact Set.mem_univ i))

/-- All literally supplied FullData rows give the right-kernel membership;
this does not assert that these rows have already been proved. -/
theorem characterEvaluation_mem_ker_of_ordinaryPi_rows
    (χ : Character) (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    characterEvaluation χ ∈ LinearMap.ker Amod.mulVecLin := by
  change Amod.mulVec (characterEvaluation χ) = 0
  funext i
  exact Amod_mulVec_characterEvaluation_coordinate_of_row χ i (hrows i)

/-- Phi(chi) is in range Nmod, via the actual proved exact right-kernel
certificate.  Integral exactness of ordinaryPi is not an input. -/
theorem characterEvaluation_mem_range_Nmod_of_ordinaryPi_rows
    (χ : Character) (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    characterEvaluation χ ∈ LinearMap.range Nmod.mulVecLin := by
  rw [← Elkies28.K28TwoLocal.ker_eq_Nrange]
  exact characterEvaluation_mem_ker_of_ordinaryPi_rows χ hrows

/-- A genuine prime already in `smallPlaces` is killed under the genuine
extension map.  This uses the true localized ideal quotient, not a raw residue
matrix. -/
theorem extended_smallPrime_modTwo_eq_zero (v : HeightOneSpectrum FactorIntegers)
    (hv : v ∈ smallPlaces) :
    Elkies28.ClassRankMatrix.modTwoQuot _
      (Additive.ofMul (ClassGroup.extendedHom FactorIntegers
        (smallPlaces.integer FactorField) v.classGroupMk)) = (0 : ModTwoClassGroup) := by
  rw [Elkies28.K28SmallLocalization.extendedHom_classGroupMk_eq_one FactorField v hv]
  exact map_zero _

/-- An ordinary prime index whose transported class is an already localized
prime has zero small-localized mod-two coordinate. -/
theorem localizedModTwo_eq_zero_of_eq_extended_smallPrime (j : Fin 92638)
    (v : HeightOneSpectrum FactorIntegers) (hv : v ∈ smallPlaces)
    (hj : ordinaryToSmall (ordinaryClass j) =
      Additive.ofMul (ClassGroup.extendedHom FactorIntegers
        (smallPlaces.integer FactorField) v.classGroupMk)) :
    localizedModTwo j = 0 := by
  rw [localizedModTwo, hj, extended_smallPrime_modTwo_eq_zero v hv]

/-- Consequently every character vanishes at that prime coordinate. -/
theorem characterEvaluation_eq_zero_of_eq_extended_smallPrime (χ : Character)
    (j : Fin 92638) (v : HeightOneSpectrum FactorIntegers) (hv : v ∈ smallPlaces)
    (hj : ordinaryToSmall (ordinaryClass j) =
      Additive.ofMul (ClassGroup.extendedHom FactorIntegers
        (smallPlaces.integer FactorField) v.classGroupMk)) :
    characterEvaluation χ j = 0 := by
  rw [characterEvaluation_apply, localizedModTwo_eq_zero_of_eq_extended_smallPrime j v hv hj]
  exact map_zero χ

/-- A complete evaluated-relation block gives the displayed Nmod equation. -/
theorem eq_Nmod_mulVec_of_ordinaryPi_rows
    (χ : Character) (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    ∃ c : Fin 20 → ZMod 2, characterEvaluation χ = Nmod.mulVec c := by
  obtain ⟨c, hc⟩ := characterEvaluation_mem_range_Nmod_of_ordinaryPi_rows χ hrows
  exact ⟨c, hc.symm⟩

/-- Every coefficient of a FullData row is supported on a single explicit
column, so a filtered set can be completed independently of this file. -/
theorem Amod_mulVec_characterEvaluation_eq_zero_of_ordinaryPi_rows
    (χ : Character) (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    Amod.mulVec (characterEvaluation χ) = 0 :=
  characterEvaluation_mem_ker_of_ordinaryPi_rows χ hrows

end
end Elkies28.K28LocalizedMod2Characters

#print sig Elkies28.K28LocalizedMod2Characters.characterEvaluation
#print sig Elkies28.K28LocalizedMod2Characters.row_mulVec_characterEvaluation_of_ordinaryPi
#print axioms Elkies28.K28LocalizedMod2Characters.characterEvaluation
#print axioms Elkies28.K28LocalizedMod2Characters.row_mulVec_characterEvaluation_of_ordinaryPi
