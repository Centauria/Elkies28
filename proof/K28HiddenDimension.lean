import K28HiddenCharacterBasis
import K28OrdinarySemanticCompat
import K28Audit.AxiomCheck

open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

noncomputable section

namespace Elkies28.K28HiddenDimension

open Elkies28.K28HiddenCharacterBasis (hiddenCharacters hiddenDim)
open Elkies28.K28OrdinarySemanticCompat

/-- The ordinary class group modulo doubles. -/
abbrev CmodTwo :=
  OrdinaryClassGroup ⧸ (TwoRankQuotient.twoMap OrdinaryClassGroup).range

/-- The mod-two presentation determined by the retained primes. -/
noncomputable def retainedPiModTwo :
    (Fin 92638 → ZMod 2) →ₗ[ZMod 2] CmodTwo :=
  ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime

/-- Descend a quadratic class character to the class group modulo doubles. -/
def hiddenQuotientHom (χ : hiddenCharacters) : CmodTwo →+ ZMod 2 :=
  QuotientAddGroup.lift (TwoRankQuotient.twoMap OrdinaryClassGroup).range χ.1 (by
    rintro _ ⟨c, rfl⟩
    change χ.1 ((2 : ℕ) • c) = 0
    rw [map_nsmul, nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul])

/-- A hidden character as a linear functional on the mod-two class group. -/
def hiddenQuotientLinear (χ : hiddenCharacters) : Module.Dual (ZMod 2) CmodTwo :=
  (hiddenQuotientHom χ).toZModLinearMap 2

/-- Hidden characters are exactly the dual annihilator of the retained presentation range. -/
def hiddenDualAnnihilatorAddEquiv :
    hiddenCharacters ≃+ (LinearMap.range retainedPiModTwo).dualAnnihilator where
  toFun χ := ⟨hiddenQuotientLinear χ, by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨x, rfl⟩ := hw
    rw [retainedPiModTwo, ordinaryPiModTwo_apply]
    simp only [map_sum, LinearMap.map_smul]
    apply Finset.sum_eq_zero
    intro j _
    change x j • χ.1 (K28OrdinaryPresentation.ordinaryClass j) = 0
    rw [χ.property j, smul_zero]⟩
  invFun φ := ⟨φ.1.toAddMonoidHom.comp (ClassRankMatrix.modTwoQuot OrdinaryClassGroup), by
    intro j
    change φ.1 (ClassRankMatrix.modTwoQuot OrdinaryClassGroup
      (K28OrdinaryPresentation.ordinaryClass j)) = 0
    apply (Submodule.mem_dualAnnihilator φ.1).mp φ.2
    refine ⟨Pi.single j 1, ?_⟩
    rw [retainedPiModTwo, ordinaryPiModTwo_apply]
    simp [K28OrdinarySemanticCompat.ordinaryClass,
      K28OrdinarySemanticCompat.ordinaryClassOfPrime,
      K28OrdinaryPresentation.ordinaryClass]⟩
  left_inv χ := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro c
    rfl
  right_inv φ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro q
    refine QuotientAddGroup.induction_on q ?_
    intro c
    rfl
  map_add' χ η := by
    apply Subtype.ext
    apply LinearMap.ext
    intro q
    refine QuotientAddGroup.induction_on q ?_
    intro c
    rfl

/-- Linear version of the hidden-character/dual-annihilator identification. -/
def hiddenDualAnnihilatorLinearEquiv :
    hiddenCharacters ≃ₗ[ZMod 2] (LinearMap.range retainedPiModTwo).dualAnnihilator :=
  { hiddenDualAnnihilatorAddEquiv with
    map_smul' := fun c χ => ZMod.map_smul hiddenDualAnnihilatorAddEquiv c χ }

/-- The hidden dimension plus the retained presentation rank is the ordinary two-rank. -/
theorem hiddenDim_add_range_finrank :
    hiddenDim + Module.finrank (ZMod 2)
      (LinearMap.range (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) =
      ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup := by
  calc
    hiddenDim + Module.finrank (ZMod 2)
        (LinearMap.range (K28OrdinarySemanticCompat.ordinaryPiModTwo
          K28OrdinaryPresentation.ordinaryPrime)) =
      Module.finrank (ZMod 2) (LinearMap.range retainedPiModTwo) + hiddenDim := by
        rw [add_comm]
        rfl
    _ = Module.finrank (ZMod 2) CmodTwo := by
      rw [hiddenDim, hiddenDualAnnihilatorLinearEquiv.finrank_eq]
      exact Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range retainedPiModTwo)
    _ = ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup :=
      TwoRankQuotient.finrank_quotient_range_eq_twoRank OrdinaryClassGroup

/-- If the retained mod-two presentation is surjective, there are no hidden characters. -/
theorem hiddenDim_eq_zero_of_surjective
    (hpi : Function.Surjective (K28OrdinarySemanticCompat.ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime)) : hiddenDim = 0 := by
  have h := hiddenDim_add_range_finrank
  rw [LinearMap.range_eq_top.mpr hpi, finrank_top,
    TwoRankQuotient.finrank_quotient_range_eq_twoRank] at h
  omega

#print sig CmodTwo
#print sig retainedPiModTwo
#print sig hiddenQuotientHom
#print sig hiddenQuotientLinear
#print sig hiddenDualAnnihilatorAddEquiv
#print sig hiddenDualAnnihilatorLinearEquiv
#print sig hiddenDim_add_range_finrank
#print sig hiddenDim_eq_zero_of_surjective

#print axioms CmodTwo
#print axioms retainedPiModTwo
#print axioms hiddenQuotientHom
#print axioms hiddenQuotientLinear
#print axioms hiddenDualAnnihilatorAddEquiv
#print axioms hiddenDualAnnihilatorLinearEquiv
#print axioms hiddenDim_add_range_finrank
#print axioms hiddenDim_eq_zero_of_surjective

assert_axioms_only CmodTwo retainedPiModTwo hiddenQuotientHom hiddenQuotientLinear
assert_axioms_only hiddenDualAnnihilatorAddEquiv hiddenDualAnnihilatorLinearEquiv
assert_axioms_only hiddenDim_add_range_finrank hiddenDim_eq_zero_of_surjective

end Elkies28.K28HiddenDimension
