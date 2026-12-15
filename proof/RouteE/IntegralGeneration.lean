import RouteE.OAIERH
import RouteE.CharacterAnalytic
import RouteE.Coverage.AllSmallPrimes
import K28CubicCoverage
import K28OrdinarySemanticCompat
import K28Audit.AxiomCheck

/-!
# Integral ordinary-class generation

This module converts non-surjectivity of the retained integral presentation into
a nonprincipal class character, transports the proved E3 prime coverage to
vanishing on every small finite-place class, and supplies the OAI completed-xi
ERH input for the field cut out by that character.
-/

open NumberField IsDedekindDomain
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28OrdinarySemanticCompat
open Elkies28.K28BFDCoverage

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Elkies28.RouteE

noncomputable section

local instance integralGenerationAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

private theorem ordinaryPi_eq_linearCombination :
    K28OrdinaryPresentation.ordinaryPi =
      Fintype.linearCombination ℤ K28OrdinaryPresentation.ordinaryClass := by
  ext x
  simp [K28OrdinaryPresentation.ordinaryPi_apply, Fintype.linearCombination]

private theorem surjective_ordinaryPi_iff_closure :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi ↔
      Subgroup.closure (Set.range (fun j : Fin 92638 =>
        (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk)) = ⊤ := by
  have hpre : Additive.toMul ⁻¹' (Set.range (fun j : Fin 92638 =>
        (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk)) =
      Set.range K28OrdinaryPresentation.ordinaryClass := by
    ext x
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, congrArg Additive.ofMul hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, rfl⟩
  have hclosure : (Subgroup.closure (Set.range (fun j : Fin 92638 =>
        (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk))).toAddSubgroup =
      AddSubgroup.closure (Set.range K28OrdinaryPresentation.ordinaryClass) := by
    rw [Subgroup.toAddSubgroup_closure, hpre]
  rw [← LinearMap.range_eq_top, ordinaryPi_eq_linearCombination,
    Fintype.range_linearCombination, ← Submodule.toAddSubgroup_eq_top,
    Submodule.span_int_eq_addSubgroupClosure]
  constructor
  · intro h
    apply Subgroup.toAddSubgroup.injective
    rw [hclosure]
    exact h
  · intro h
    rw [← hclosure, h]
    rfl

/-- A failed retained integral presentation produces a nonprincipal class
character killing every retained ordinary prime class. -/
theorem exists_classChar_of_not_surjective_ordinaryPi
    (h : ¬ Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    ∃ κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ,
      κ ≠ 1 ∧ ∀ j : Fin 92638,
        κ (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk = 1 := by
  classical
  let C := ClassGroup (𝓞 K28Cubic.K)
  let B : Subgroup C := Subgroup.closure (Set.range (fun j : Fin 92638 =>
    (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk))
  have hB : B ≠ ⊤ := by
    intro htop
    exact h (surjective_ordinaryPi_iff_closure.mpr htop)
  letI : Nontrivial (C ⧸ B) := QuotientGroup.nontrivial_iff.mpr hB
  letI : Fintype (C ⧸ B) := Fintype.ofFinite _
  letI : Fintype ((C ⧸ B) →* Multiplicative New.QZ) := Fintype.ofFinite _
  have hcard : 1 < Fintype.card ((C ⧸ B) →* Multiplicative New.QZ) := by
    rw [New.card_hom_mulQZ]
    exact Fintype.one_lt_card
  letI : Nontrivial ((C ⧸ B) →* Multiplicative New.QZ) :=
    Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨ψ, hψ⟩ := exists_ne (1 : (C ⧸ B) →* Multiplicative New.QZ)
  let κ : C →* Multiplicative New.QZ := ψ.comp (QuotientGroup.mk' B)
  have hκ : κ ≠ 1 := by
    intro hκ1
    apply hψ
    apply MonoidHom.ext
    intro q
    obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective B q
    subst q
    simpa [κ] using DFunLike.congr_fun hκ1 c
  refine ⟨κ, hκ, ?_⟩
  intro j
  change ψ (QuotientGroup.mk' B
    (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk) = 1
  have hj : QuotientGroup.mk' B
      (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (Set.mem_range_self j))
  rw [hj, map_one]

/-- If every nonprincipal class character detects a retained prime, the retained
integral presentation is surjective. -/
theorem surjective_ordinaryPi_of_forall_classChar
    (h : ∀ κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ,
      κ ≠ 1 → (∀ j : Fin 92638,
        κ (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk = 1) → False) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi := by
  by_contra hsurj
  obtain ⟨κ, hκ, hsmall⟩ := exists_classChar_of_not_surjective_ordinaryPi hsurj
  exact h κ hκ hsmall

/-- E3 coverage and the cubic degree-two/three closure argument give vanishing
of a candidate obstruction on every small finite-place class. -/
theorem hsmall_of_allSmallPrimeCover
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ : ∀ j : Fin 92638,
      κ (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk = 1) :
    ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < 501264 → κ v.classGroupMk = 1 := by
  have hprimeNorm : primeNormSmallPrimeClasses K28Cubic.K 501264 ⊆ κ.ker := by
    rintro _ ⟨v, ⟨hv, hprime⟩, rfl⟩
    obtain ⟨j, hj⟩ := RouteE.Coverage.allSmallPrimeCover v hv hprime
    change κ v.classGroupMk = 1
    have heq : (K28OrdinaryPresentation.ordinaryPrime j).classGroupMk =
        v.classGroupMk := by
      exact congrArg Additive.toMul hj
    rw [← heq]
    exact hκ j
  have hsmall : BDFExact.smallPrimeClasses K28Cubic.K 501264 ⊆ κ.ker :=
    (smallPrimeClasses_subset_closure_primeNorm 501264).trans
      ((Subgroup.closure_le κ.ker).mpr hprimeNorm)
  intro v hv
  exact hsmall ⟨v, hv, rfl⟩

/-- OAI ERH for the class field cut out by an arbitrary class character. -/
theorem completedXiERH_classQuadraticH_character_of_oai
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) :
    CompletedXiERH (K28Backward.classQuadraticH κ) := by
  letI : NumberField.IsTotallyReal (K28Backward.classQuadraticH κ) :=
    K28Backward.k28_isTotallyReal_classQuadraticH κ
  apply CompletedXiERH_of_entireWitness (F := K28Backward.classQuadraticH κ)
  exact entireERHWitness_of_oai (K28Backward.classQuadraticH κ)

/-- The retained integral ordinary-class presentation is surjective. -/
theorem surjective_ordinaryPi_routeE :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi := by
  apply surjective_ordinaryPi_of_forall_classChar
  intro κ hκ hretained
  exact no_classCharacterObstruction_501264 κ hκ
    (hsmall_of_allSmallPrimeCover hretained)
    completedXiERH_K28_of_oai
    (completedXiERH_classQuadraticH_character_of_oai κ)
    completedXiERH_rat_of_oai

/-- Integral generation implies mod-two generation of the same retained family. -/
theorem surjective_ordinaryPiModTwo_of_surjective_ordinaryPi
    (h : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    Function.Surjective (K28OrdinarySemanticCompat.ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime) := by
  rw [K28OrdinarySemanticCompat.produced_surjective_ordinaryPiModTwo_iff_twoSpan,
    F2Duality.twoSpan_eq_top_iff_forall_char]
  intro χ hχ
  apply AddMonoidHom.ext
  intro c
  obtain ⟨x, rfl⟩ := h c
  rw [K28OrdinaryPresentation.ordinaryPi_apply, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_zsmul]
  have hxj : χ (K28OrdinaryPresentation.ordinaryClass j) = 0 := hχ _ ⟨j, rfl⟩
  rw [hxj, zsmul_zero]

/-- The produced retained family generates the ordinary class group modulo squares. -/
theorem surjective_ordinaryPiModTwo_routeE :
    Function.Surjective (K28OrdinarySemanticCompat.ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime) :=
  surjective_ordinaryPiModTwo_of_surjective_ordinaryPi surjective_ordinaryPi_routeE

#print sig exists_classChar_of_not_surjective_ordinaryPi
#print sig surjective_ordinaryPi_of_forall_classChar
#print sig hsmall_of_allSmallPrimeCover
#print sig completedXiERH_classQuadraticH_character_of_oai
#print sig surjective_ordinaryPi_routeE
#print sig surjective_ordinaryPiModTwo_of_surjective_ordinaryPi
#print sig surjective_ordinaryPiModTwo_routeE

assert_axioms_only exists_classChar_of_not_surjective_ordinaryPi
assert_axioms_only surjective_ordinaryPi_of_forall_classChar
assert_axioms_only hsmall_of_allSmallPrimeCover
assert_axioms_only completedXiERH_classQuadraticH_character_of_oai
assert_axioms_only surjective_ordinaryPi_routeE
assert_axioms_only surjective_ordinaryPiModTwo_of_surjective_ordinaryPi
assert_axioms_only surjective_ordinaryPiModTwo_routeE

end
end Elkies28.RouteE
