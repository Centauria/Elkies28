import K28JointIndependence
import K28HiddenDimension
import K28AB14ClassNumberUpper
import K28OddPrimaryClosure
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB25: the class-number upper bound alone determines the ordinary class group

The unconditional joint square-class bound of AB1 gives
`20 + hiddenDim <= twoRank C`.  If the ordinary class number is `2^20`, then
`twoRank C <= 20` by Lagrange, so both bounds force `hiddenDim = 0` and
`twoRank C = 20`.  The dimension identity for the retained mod-two map then
forces its range to be all of `C / 2C`, and the equal cardinalities force
`2C = 0`.  Hence the actual ordinary class group is elementary abelian of
rank twenty.  None of these statements uses the all-row relations, mod-two
generation, integral generation, or the presented cardinality.

The same conclusions follow from `NumberField.classNumber K28Cubic.K < 2^21`
through AB14, which converts this upper bound into `classNumber = 2^20` using
the unconditional lower bound `2^20 | classNumber`.
-/

namespace Elkies28.K28AB25ClassNumberStructure

open NumberField
open K28OrdinaryPresentation K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat K28HiddenCharacterBasis K28HiddenDimension

noncomputable section

/-- Lagrange converts an exact class number `2^20` into the upper rank bound. -/
private theorem twoRank_le_twenty_of_classNumber_eq_two_pow_twenty
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    ClassCount.twoRank OrdinaryClassGroup28 ≤ 20 := by
  have hdvd : 2 ^ ClassCount.twoRank OrdinaryClassGroup28 ∣ 2 ^ 20 := by
    have h := ClassCount.two_pow_twoRank_dvd_card (C := OrdinaryClassGroup28)
    rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup, hclass] at h
    exact h
  have hle : 2 ^ ClassCount.twoRank OrdinaryClassGroup28 ≤ 2 ^ 20 :=
    Nat.le_of_dvd (by norm_num) hdvd
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle

/-- Under the exact class number `2^20`, the hidden quadratic character space
vanishes, with no row or generation hypothesis. -/
theorem hiddenDim_eq_zero_of_classNumber_eq_two_pow_twenty
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    hiddenDim = 0 := by
  have hlow := K28JointIndependence.twenty_add_hiddenDim_le_twoRank
  have hup := twoRank_le_twenty_of_classNumber_eq_two_pow_twenty hclass
  omega

/-- Under the exact class number `2^20`, the ordinary class group has two-rank
twenty, with no row or generation hypothesis. -/
theorem ordinary_twoRank_eq_twenty_of_classNumber_eq_two_pow_twenty
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    ClassCount.twoRank OrdinaryClassGroup28 = 20 := by
  have hdim := hiddenDim_eq_zero_of_classNumber_eq_two_pow_twenty hclass
  have hlow := K28JointIndependence.twenty_add_hiddenDim_le_twoRank
  have hup := twoRank_le_twenty_of_classNumber_eq_two_pow_twenty hclass
  omega

/-- Under the exact class number `2^20`, the actual ordinary mod-two map is
surjective.  This is an unconditional statement about the actual map. -/
theorem ordinaryPiModTwo_surjective_of_classNumber_eq_two_pow_twenty
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) := by
  have hdim := hiddenDim_eq_zero_of_classNumber_eq_two_pow_twenty hclass
  have htwo := ordinary_twoRank_eq_twenty_of_classNumber_eq_two_pow_twenty hclass
  have hrange : Module.finrank (ZMod 2)
      (LinearMap.range (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) = 20 := by
    have h := K28HiddenDimension.hiddenDim_add_range_finrank
    rw [hdim, zero_add] at h
    exact h.trans htwo
  have hfac : Module.finrank (ZMod 2)
      (LinearMap.range (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) =
      Module.finrank (ZMod 2)
        (OrdinaryClassGroup28 ⧸
          (TwoRankQuotient.twoMap OrdinaryClassGroup28).range) := by
    rw [hrange, TwoRankQuotient.finrank_quotient_range_eq_twoRank, htwo]
  have htop : LinearMap.range (K28OrdinarySemanticCompat.ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfac
  exact LinearMap.range_eq_top.mp htop

/-- Under the exact class number `2^20`, every element of the actual ordinary
class group is killed by two. -/
theorem ordinary_two_smul_eq_zero_of_classNumber_eq_two_pow_twenty
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    ∀ x : OrdinaryClassGroup28, (2 : ℕ) • x = 0 := by
  let T : AddSubgroup OrdinaryClassGroup28 :=
    (TwoRankQuotient.twoMap OrdinaryClassGroup28).range
  have hquot : Nat.card (OrdinaryClassGroup28 ⧸ T) = 2 ^ 20 := by
    have h := TwoRankQuotient.card_quotient_range_eq_card_twoTorsion
      (C := OrdinaryClassGroup28)
    rw [ClassCount.card_twoTorsion_eq_pow,
      ordinary_twoRank_eq_twenty_of_classNumber_eq_two_pow_twenty hclass] at h
    exact h
  have hcardC : Nat.card OrdinaryClassGroup28 = 2 ^ 20 := by
    rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup, hclass]
  have hprod : Nat.card OrdinaryClassGroup28 =
      Nat.card (OrdinaryClassGroup28 ⧸ T) * Nat.card T :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup T
  have hcardT : Nat.card T = 1 := by
    have h : (2 ^ 20 : ℕ) = (2 ^ 20 : ℕ) * Nat.card T := by
      calc
        (2 ^ 20 : ℕ) = Nat.card OrdinaryClassGroup28 := hcardC.symm
        _ = Nat.card (OrdinaryClassGroup28 ⧸ T) * Nat.card T := hprod
        _ = (2 ^ 20 : ℕ) * Nat.card T := by rw [hquot]
    have h2 : (2 ^ 20 : ℕ) * Nat.card T = (2 ^ 20 : ℕ) * 1 := by
      rw [mul_one]
      exact h.symm
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2
  have hTbot : T = ⊥ := T.eq_bot_of_card_eq hcardT
  intro x
  have hmem : (2 : ℕ) • x ∈ T := ⟨x, rfl⟩
  have hbot : (2 : ℕ) • x ∈ (⊥ : AddSubgroup OrdinaryClassGroup28) := by
    simpa only [hTbot] using hmem
  simpa using hbot

/-- Under the exact class number `2^20`, the actual ordinary class group is
`(Fin 20 -> ZMod 2)`, with no row, generation, or presentation hypothesis. -/
noncomputable def ordinaryClassGroup_equiv_twoPow_of_classNumber_eq_two_pow_twenty
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) :=
  K28OddPrimaryClosure.elementaryAddEquivOfCard
    (ordinary_two_smul_eq_zero_of_classNumber_eq_two_pow_twenty hclass)
    (by rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup, hclass])

/-- Cardinal form under the exact class number `2^20`. -/
theorem ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_eq_two_pow_twenty
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Nat.card OrdinaryClassGroup28 = 2 ^ 20 := by
  rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup, hclass]

/-- The class-number upper bound `classNumber < 2^21` forces vanishing of the
hidden quadratic character space, with no row or generation hypothesis. -/
theorem hiddenDim_eq_zero_of_classNumber_lt_two_pow_succ
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    hiddenDim = 0 :=
  hiddenDim_eq_zero_of_classNumber_eq_two_pow_twenty
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ hlt)

/-- The class-number upper bound `classNumber < 2^21` forces two-rank twenty,
with no row or generation hypothesis. -/
theorem ordinary_twoRank_eq_twenty_of_classNumber_lt_two_pow_succ
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    ClassCount.twoRank OrdinaryClassGroup28 = 20 :=
  ordinary_twoRank_eq_twenty_of_classNumber_eq_two_pow_twenty
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ hlt)

/-- The class-number upper bound `classNumber < 2^21` alone forces the actual
ordinary mod-two map to be surjective. -/
theorem ordinaryPiModTwo_surjective_of_classNumber_lt_two_pow_succ
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) :=
  ordinaryPiModTwo_surjective_of_classNumber_eq_two_pow_twenty
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ hlt)

/-- The class-number upper bound `classNumber < 2^21` forces exponent two in
the actual ordinary class group. -/
theorem ordinary_two_smul_eq_zero_of_classNumber_lt_two_pow_succ
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    ∀ x : OrdinaryClassGroup28, (2 : ℕ) • x = 0 :=
  ordinary_two_smul_eq_zero_of_classNumber_eq_two_pow_twenty
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ hlt)

/-- The class-number upper bound `classNumber < 2^21` alone determines the
actual ordinary class group as `(Fin 20 -> ZMod 2)`. -/
noncomputable def ordinaryClassGroup_equiv_twoPow_of_classNumber_lt_two_pow_succ
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) :=
  ordinaryClassGroup_equiv_twoPow_of_classNumber_eq_two_pow_twenty
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ hlt)

/-- Cardinal form under the class-number upper bound `classNumber < 2^21`. -/
theorem ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_lt_two_pow_succ
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Nat.card OrdinaryClassGroup28 = 2 ^ 20 :=
  ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_eq_two_pow_twenty
    (K28AB14ClassNumberUpper.ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ hlt)

#print sig hiddenDim_eq_zero_of_classNumber_eq_two_pow_twenty
#print sig ordinary_twoRank_eq_twenty_of_classNumber_eq_two_pow_twenty
#print sig ordinaryPiModTwo_surjective_of_classNumber_eq_two_pow_twenty
#print sig ordinary_two_smul_eq_zero_of_classNumber_eq_two_pow_twenty
#print sig ordinaryClassGroup_equiv_twoPow_of_classNumber_eq_two_pow_twenty
#print sig ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_eq_two_pow_twenty
#print sig hiddenDim_eq_zero_of_classNumber_lt_two_pow_succ
#print sig ordinary_twoRank_eq_twenty_of_classNumber_lt_two_pow_succ
#print sig ordinaryPiModTwo_surjective_of_classNumber_lt_two_pow_succ
#print sig ordinary_two_smul_eq_zero_of_classNumber_lt_two_pow_succ
#print sig ordinaryClassGroup_equiv_twoPow_of_classNumber_lt_two_pow_succ
#print sig ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_lt_two_pow_succ

#print axioms hiddenDim_eq_zero_of_classNumber_eq_two_pow_twenty
#print axioms ordinary_twoRank_eq_twenty_of_classNumber_eq_two_pow_twenty
#print axioms ordinaryPiModTwo_surjective_of_classNumber_eq_two_pow_twenty
#print axioms ordinary_two_smul_eq_zero_of_classNumber_eq_two_pow_twenty
#print axioms ordinaryClassGroup_equiv_twoPow_of_classNumber_eq_two_pow_twenty
#print axioms ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_eq_two_pow_twenty
#print axioms hiddenDim_eq_zero_of_classNumber_lt_two_pow_succ
#print axioms ordinary_twoRank_eq_twenty_of_classNumber_lt_two_pow_succ
#print axioms ordinaryPiModTwo_surjective_of_classNumber_lt_two_pow_succ
#print axioms ordinary_two_smul_eq_zero_of_classNumber_lt_two_pow_succ
#print axioms ordinaryClassGroup_equiv_twoPow_of_classNumber_lt_two_pow_succ
#print axioms ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_lt_two_pow_succ

assert_axioms_only hiddenDim_eq_zero_of_classNumber_eq_two_pow_twenty
  ordinary_twoRank_eq_twenty_of_classNumber_eq_two_pow_twenty
  ordinaryPiModTwo_surjective_of_classNumber_eq_two_pow_twenty
  ordinary_two_smul_eq_zero_of_classNumber_eq_two_pow_twenty
  ordinaryClassGroup_equiv_twoPow_of_classNumber_eq_two_pow_twenty
  ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_eq_two_pow_twenty
  hiddenDim_eq_zero_of_classNumber_lt_two_pow_succ
  ordinary_twoRank_eq_twenty_of_classNumber_lt_two_pow_succ
  ordinaryPiModTwo_surjective_of_classNumber_lt_two_pow_succ
  ordinary_two_smul_eq_zero_of_classNumber_lt_two_pow_succ
  ordinaryClassGroup_equiv_twoPow_of_classNumber_lt_two_pow_succ
  ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_lt_two_pow_succ

end

end Elkies28.K28AB25ClassNumberStructure
