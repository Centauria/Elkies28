import K28OrdinarySemanticCompat
import K28AnalyticClassNumber

set_option maxRecDepth 1000000

/-!
# Odd-primary consequences of a finite class-number bound

This module separates arithmetic information about the genuine ordinary class
group from information about the relation presentation. It proves no row
relations, generation theorem, class-number value, or integral-kernel equality.
All such inputs below are visible premises.
-/

open NumberField

namespace Elkies28.K28OddPrimaryFiniteIndex

noncomputable section

/-- If a finite additive commutative group has `2`-rank twenty and order less
than `2^22`, then its order has exactly three possible values.

The proof uses only Lagrange factorization for the subgroup `2C`: the quotient
`C/2C` has order `2^20`, so `Nat.card C = 2^20 * Nat.card (2C)` and the second
factor is a positive integer less than four. -/
theorem card_eq_two_pow_20_or_two_pow_21_or_three_mul
    (C : Type*) [AddCommGroup C] [Fintype C]
    (hg : ClassCount.twoRank C = 20) (hc : Nat.card C < 2 ^ 22) :
    Nat.card C = 2 ^ 20 ∨ Nat.card C = 2 ^ 21 ∨ Nat.card C = 3 * 2 ^ 20 := by
  have hq : Nat.card (C ⧸ (TwoRankQuotient.twoMap C).range) = 2 ^ 20 := by
    rw [TwoRankQuotient.card_quotient_range_eq_card_twoTorsion,
      ClassCount.card_twoTorsion_eq_pow, hg]
  have hfactor :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (TwoRankQuotient.twoMap C).range
  rw [hq] at hfactor
  have hpos : 0 < Nat.card (TwoRankQuotient.twoMap C).range := Nat.card_pos
  have hc' : 2 ^ 20 * Nat.card (TwoRankQuotient.twoMap C).range < 2 ^ 20 * 4 := by
    calc
      2 ^ 20 * Nat.card (TwoRankQuotient.twoMap C).range = Nat.card C := hfactor.symm
      _ < 2 ^ 22 := hc
      _ = 2 ^ 20 * 4 := by norm_num
  have hm : Nat.card (TwoRankQuotient.twoMap C).range < 4 :=
    (Nat.mul_lt_mul_left (by norm_num : 0 < 2 ^ 20)).mp hc'
  have hm' : Nat.card (TwoRankQuotient.twoMap C).range = 1 ∨
      Nat.card (TwoRankQuotient.twoMap C).range = 2 ∨
      Nat.card (TwoRankQuotient.twoMap C).range = 3 := by omega
  rcases hm' with h | h | h
  · exact Or.inl (by rw [hfactor, h]; norm_num)
  · exact Or.inr (Or.inl (by rw [hfactor, h]; norm_num))
  · exact Or.inr (Or.inr (by rw [hfactor, h]; norm_num))

/-- Excluding the sole possible odd factor three sharpens the preceding
trichotomy to a genuine power-of-two dichotomy. -/
theorem card_eq_two_pow_20_or_two_pow_21_of_not_three_dvd
    (C : Type*) [AddCommGroup C] [Fintype C]
    (hg : ClassCount.twoRank C = 20) (hc : Nat.card C < 2 ^ 22)
    (h3 : ¬ 3 ∣ Nat.card C) :
    Nat.card C = 2 ^ 20 ∨ Nat.card C = 2 ^ 21 := by
  rcases card_eq_two_pow_20_or_two_pow_21_or_three_mul C hg hc with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (h3 ⟨2 ^ 20, h⟩)

/-- For the actual retained matrix, all-row relations and mod-square
generation give the upper bound `g ≤ 20`; an independently supplied lower
bound therefore determines the ordinary class-group `2`-rank. -/
theorem ordinary_twoRank_eq_twenty_of_lower_bound
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime))
    (hg : 20 ≤ ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup) :
    ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup = 20 := by
  have hr := K28OrdinarySemanticCompat.produced_finrank_range_le_twenty_of_raw_relations
    hrows
  rw [LinearMap.range_eq_top.mpr hgen, finrank_top] at hr
  have hu : ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup ≤ 20 := by
    rw [← TwoRankQuotient.finrank_quotient_range_eq_twoRank]
    exact hr
  omega

/-- Integral generation of the actual ordinary class map induces generation of
its direct mod-square quotient map. -/
theorem surjective_ordinaryPiModTwo_of_surjective_ordinaryPi
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective
    (TwoRankQuotient.twoMap K28OrdinarySemanticCompat.OrdinaryClassGroup).range y
  obtain ⟨v, rfl⟩ := hpi x
  refine ⟨K28OrdinarySemanticCompat.rawRowModTwoHom v, ?_⟩
  rw [← K28OrdinarySemanticCompat.produced_ordinaryPi_eq_rankBridgePi]
  change K28OrdinarySemanticCompat.ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime
        (K28OrdinarySemanticCompat.rawRowModTwo v) =
    ClassRankMatrix.modTwoQuot K28OrdinarySemanticCompat.OrdinaryClassGroup
      (K28OrdinarySemanticCompat.ordinaryPi K28OrdinaryPresentation.ordinaryPrime v)
  exact K28OrdinarySemanticCompat.ordinaryPiModTwo_rawRow
    K28OrdinaryPresentation.ordinaryPrime v

/-- A bounded odd-primary reduction for the genuine K28 ordinary class number.
Neither the row-relation and generation premises nor the analytic inequality
and class `2`-rank lower bound are proved here. -/
theorem ordinary_classNumber_trichotomy
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime))
    (hg : 20 ≤ ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup)
    (han : NumberField.dedekindZeta_residue K28Cubic.K *
        Real.sqrt (K28Cubic.Dfield : ℝ) <
      2 ^ 24 * NumberField.Units.regulator K28Cubic.K) :
    NumberField.classNumber K28Cubic.K = 2 ^ 20 ∨
      NumberField.classNumber K28Cubic.K = 2 ^ 21 ∨
      NumberField.classNumber K28Cubic.K = 3 * 2 ^ 20 := by
  have hg20 := ordinary_twoRank_eq_twenty_of_lower_bound hrows hgen hg
  have hc : Nat.card K28OrdinarySemanticCompat.OrdinaryClassGroup < 2 ^ 22 := by
    rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup]
    exact K28AnalyticClassNumber.classNumber_lt_two_pow_22_iff_analytic.mpr han
  have h := card_eq_two_pow_20_or_two_pow_21_or_three_mul
    K28OrdinarySemanticCompat.OrdinaryClassGroup hg20 hc
  rwa [K28AnalyticClassNumber.natCard_ordinaryClassGroup] at h

/-- The same reduction using integral, rather than separately postulated
mod-square, ordinary generation. Excluding three as a divisor leaves only the
two possible powers of two. -/
theorem ordinary_classNumber_dichotomy_of_not_three_dvd
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi)
    (hg : 20 ≤ ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup)
    (han : NumberField.dedekindZeta_residue K28Cubic.K *
        Real.sqrt (K28Cubic.Dfield : ℝ) <
      2 ^ 24 * NumberField.Units.regulator K28Cubic.K)
    (h3 : ¬ 3 ∣ NumberField.classNumber K28Cubic.K) :
    NumberField.classNumber K28Cubic.K = 2 ^ 20 ∨
      NumberField.classNumber K28Cubic.K = 2 ^ 21 := by
  have hg20 := ordinary_twoRank_eq_twenty_of_lower_bound hrows
    (surjective_ordinaryPiModTwo_of_surjective_ordinaryPi hpi) hg
  have hc : Nat.card K28OrdinarySemanticCompat.OrdinaryClassGroup < 2 ^ 22 := by
    rw [K28AnalyticClassNumber.natCard_ordinaryClassGroup]
    exact K28AnalyticClassNumber.classNumber_lt_two_pow_22_iff_analytic.mpr han
  have h3' : ¬ 3 ∣ Nat.card K28OrdinarySemanticCompat.OrdinaryClassGroup := by
    rwa [K28AnalyticClassNumber.natCard_ordinaryClassGroup]
  have h := card_eq_two_pow_20_or_two_pow_21_of_not_three_dvd
    K28OrdinarySemanticCompat.OrdinaryClassGroup hg20 hc h3'
  rwa [K28AnalyticClassNumber.natCard_ordinaryClassGroup] at h

/-- The actual relation presentation maps onto the genuine class group. Hence
its finite index, whenever finite, is divisible by the true class number. -/
theorem ordinary_class_card_dvd_presented_card
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    Nat.card K28IntegralKernelObstruction.OrdinaryClassGroup28 ∣
      Nat.card (K28IntegralKernelObstruction.OrdinaryCoordinates ⧸
        K28IntegralKernelObstruction.fullMatrixRelations) := by
  have hrel : K28IntegralKernelObstruction.fullMatrixRelations ≤
      LinearMap.ker K28OrdinaryPresentation.ordinaryPi := by
    rw [K28IntegralKernelObstruction.fullMatrixRelations, Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact hrows i
  let q := K28IntegralKernelObstruction.presentedMap
    K28OrdinaryPresentation.ordinaryPi
    K28IntegralKernelObstruction.fullMatrixRelations hrel
  have hq : Function.Surjective q :=
    K28IntegralKernelObstruction.presentedMap_surjective hrel hpi
  exact AddSubgroup.card_dvd_of_surjective (f := q.toAddMonoidHom) hq

/-- A mod-three condition on the actual presented quotient, rather than an
independent arithmetic assumption on the class group, suffices for the
power-of-two dichotomy. The premise `hG3` also rules out the infinite case,
for which `Nat.card` would be zero and hence divisible by three. -/
theorem ordinary_classNumber_dichotomy_of_presented_not_three_dvd
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi)
    (hg : 20 ≤ ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup)
    (han : NumberField.dedekindZeta_residue K28Cubic.K *
        Real.sqrt (K28Cubic.Dfield : ℝ) <
      2 ^ 24 * NumberField.Units.regulator K28Cubic.K)
    (hG3 : ¬ 3 ∣ Nat.card (K28IntegralKernelObstruction.OrdinaryCoordinates ⧸
      K28IntegralKernelObstruction.fullMatrixRelations)) :
    NumberField.classNumber K28Cubic.K = 2 ^ 20 ∨
      NumberField.classNumber K28Cubic.K = 2 ^ 21 := by
  have hdvd := ordinary_class_card_dvd_presented_card hrows hpi
  have h3nat : ¬ 3 ∣ Nat.card K28IntegralKernelObstruction.OrdinaryClassGroup28 := by
    intro h3C
    exact hG3 (dvd_trans h3C hdvd)
  have h3 : ¬ 3 ∣ NumberField.classNumber K28Cubic.K := by
    rwa [← K28AnalyticClassNumber.natCard_ordinaryClassGroup]
  exact ordinary_classNumber_dichotomy_of_not_three_dvd hrows hpi hg han h3

#print sig card_eq_two_pow_20_or_two_pow_21_or_three_mul
#print sig card_eq_two_pow_20_or_two_pow_21_of_not_three_dvd
#print sig ordinary_twoRank_eq_twenty_of_lower_bound
#print sig surjective_ordinaryPiModTwo_of_surjective_ordinaryPi
#print sig ordinary_classNumber_trichotomy
#print sig ordinary_classNumber_dichotomy_of_not_three_dvd
#print sig ordinary_class_card_dvd_presented_card
#print sig ordinary_classNumber_dichotomy_of_presented_not_three_dvd
#print axioms card_eq_two_pow_20_or_two_pow_21_or_three_mul
#print axioms card_eq_two_pow_20_or_two_pow_21_of_not_three_dvd
#print axioms ordinary_twoRank_eq_twenty_of_lower_bound
#print axioms surjective_ordinaryPiModTwo_of_surjective_ordinaryPi
#print axioms ordinary_classNumber_trichotomy
#print axioms ordinary_classNumber_dichotomy_of_not_three_dvd
#print axioms ordinary_class_card_dvd_presented_card
#print axioms ordinary_classNumber_dichotomy_of_presented_not_three_dvd

end
end Elkies28.K28OddPrimaryFiniteIndex
