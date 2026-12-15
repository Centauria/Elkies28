import K28AB22ClassNumberValuation
import K28AB1Final
import K28HiddenDimension
import K28ActualTwoTorsionShort
import K28Audit.AxiomCheck

/-!
# AB23: equivalent forms of ordinary mod-two generation

Under the actual all-row relations `hrows`, the following are equivalent:

* `ordinaryPiModTwo` is surjective;
* the ordinary class group has two-rank twenty;
* the hidden quadratic character dimension is zero;
* the ordinary class number has exact `2`-adic valuation twenty;
* `2 ^ 21` does not divide the ordinary class number.

The last two statements use the actual lower bound `2 ^ 20 ∣ classNumber`
proved independently in `K28ActualTwoTorsionShort`.
-/

namespace Elkies28.K28AB23ModTwoEquivalents

open K28OrdinaryPresentation K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat K28HiddenCharacterBasis K28HiddenDimension

noncomputable section

/-- Under actual all-row relations, mod-two generation is equivalent to the
ordinary class group having two-rank twenty. -/
theorem ordinaryPiModTwo_surjective_iff_twoRank_eq_twenty
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Surjective
        (K28OrdinarySemanticCompat.ordinaryPiModTwo
          K28OrdinaryPresentation.ordinaryPrime) ↔
      ClassCount.twoRank OrdinaryClassGroup28 = 20 := by
  constructor
  · intro hgen
    exact K28AB5ModTwoGeneration.ordinary_twoRank_eq_twenty_of_raw_relations_and_modTwo_surjective
      hrows hgen
  · intro htwo
    have hrange : Module.finrank (ZMod 2)
        (LinearMap.range (K28OrdinarySemanticCompat.ordinaryPiModTwo
          K28OrdinaryPresentation.ordinaryPrime)) = 20 :=
      K28AB1Final.ordinary_range_finrank_eq_twenty_of_raw_relations hrows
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

/-- Under actual all-row relations, mod-two generation is equivalent to the
vanishing of the hidden quadratic character dimension. -/
theorem ordinaryPiModTwo_surjective_iff_hiddenDim_eq_zero
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Surjective
        (K28OrdinarySemanticCompat.ordinaryPiModTwo
          K28OrdinaryPresentation.ordinaryPrime) ↔
      hiddenDim = 0 := by
  constructor
  · exact K28HiddenDimension.hiddenDim_eq_zero_of_surjective
  · intro hdim
    apply (ordinaryPiModTwo_surjective_iff_twoRank_eq_twenty hrows).mpr
    have h := K28HiddenDimension.hiddenDim_add_range_finrank
    rw [hdim, zero_add,
      K28AB1Final.ordinary_range_finrank_eq_twenty_of_raw_relations hrows] at h
    exact h.symm

/-- The exact `2`-adic valuation of the real ordinary class number is twenty
iff `2 ^ 21` does not divide it (using the unconditional lower bound `2 ^ 20`). -/
theorem classNumber_factorization_two_iff_not_two_pow_succ_dvd :
    (NumberField.classNumber K28Cubic.K).factorization 2 = 20 ↔
      ¬ 2 ^ 21 ∣ NumberField.classNumber K28Cubic.K := by
  have hdvd : 2 ^ 20 ∣ NumberField.classNumber K28Cubic.K :=
    (K28ActualTwoTorsionShort.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber).2
  have hne : NumberField.classNumber K28Cubic.K ≠ 0 :=
    NumberField.classNumber_ne_zero K28Cubic.K
  constructor
  · intro hfac h21
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h21
    rw [hfac] at hle
    omega
  · intro hnot
    have hge : 20 ≤ (NumberField.classNumber K28Cubic.K).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hdvd
    have hle : ¬ 21 ≤ (NumberField.classNumber K28Cubic.K).factorization 2 := by
      intro h21
      exact hnot ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h21)
    omega

/-- Mod-two generation is equivalent to `2 ^ 21` not dividing the real ordinary
class number. -/
theorem ordinaryPiModTwo_surjective_iff_classNumber_not_two_pow_succ_dvd
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Surjective
        (K28OrdinarySemanticCompat.ordinaryPiModTwo
          K28OrdinaryPresentation.ordinaryPrime) ↔
      ¬ 2 ^ 21 ∣ NumberField.classNumber K28Cubic.K := by
  rw [K28AB22ClassNumberValuation.ordinaryPiModTwo_surjective_iff_classNumber_factorization_two
    hrows, classNumber_factorization_two_iff_not_two_pow_succ_dvd]

/-- Under actual all-row relations, two-rank twenty is equivalent to the real
ordinary class number having exact `2`-adic valuation twenty. -/
theorem twoRank_eq_twenty_iff_classNumber_factorization_two
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    ClassCount.twoRank OrdinaryClassGroup28 = 20 ↔
      (NumberField.classNumber K28Cubic.K).factorization 2 = 20 := by
  exact (ordinaryPiModTwo_surjective_iff_twoRank_eq_twenty hrows).symm.trans
    (K28AB22ClassNumberValuation.ordinaryPiModTwo_surjective_iff_classNumber_factorization_two
      hrows)

/-- Under actual all-row relations, hidden quadratic dimension zero is
equivalent to two-rank twenty. -/
theorem hiddenDim_eq_zero_iff_twoRank_eq_twenty
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    hiddenDim = 0 ↔ ClassCount.twoRank OrdinaryClassGroup28 = 20 := by
  exact (ordinaryPiModTwo_surjective_iff_hiddenDim_eq_zero hrows).symm.trans
    (ordinaryPiModTwo_surjective_iff_twoRank_eq_twenty hrows)

#print sig ordinaryPiModTwo_surjective_iff_twoRank_eq_twenty
#print sig ordinaryPiModTwo_surjective_iff_hiddenDim_eq_zero
#print sig classNumber_factorization_two_iff_not_two_pow_succ_dvd
#print sig ordinaryPiModTwo_surjective_iff_classNumber_not_two_pow_succ_dvd
#print sig twoRank_eq_twenty_iff_classNumber_factorization_two
#print sig hiddenDim_eq_zero_iff_twoRank_eq_twenty

#print axioms ordinaryPiModTwo_surjective_iff_twoRank_eq_twenty
#print axioms ordinaryPiModTwo_surjective_iff_hiddenDim_eq_zero
#print axioms classNumber_factorization_two_iff_not_two_pow_succ_dvd
#print axioms ordinaryPiModTwo_surjective_iff_classNumber_not_two_pow_succ_dvd
#print axioms twoRank_eq_twenty_iff_classNumber_factorization_two
#print axioms hiddenDim_eq_zero_iff_twoRank_eq_twenty

assert_axioms_only
  ordinaryPiModTwo_surjective_iff_twoRank_eq_twenty
  ordinaryPiModTwo_surjective_iff_hiddenDim_eq_zero
  classNumber_factorization_two_iff_not_two_pow_succ_dvd
  ordinaryPiModTwo_surjective_iff_classNumber_not_two_pow_succ_dvd
  twoRank_eq_twenty_iff_classNumber_factorization_two
  hiddenDim_eq_zero_iff_twoRank_eq_twenty

end

end Elkies28.K28AB23ModTwoEquivalents
