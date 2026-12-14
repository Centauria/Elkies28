import K28AB5ModTwoGeneration
import K28AB6IntegralKernel
import K28AnalyticClassNumber
import K28OddPrimaryClosure
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB10: the conditional ordinary class-number endpoint and odd-part split

The first group of results supplies the missing bridge from a cardinality
certificate for the literal presentation and integral generation to the
ordinary class number.  The second group makes the open odd factor explicit:
under mod-two generation the actual retraction kernel has odd order, so the
ordinary class group is literally `(Fin 20 -> ZMod 2) x D` with `D` odd.

No generation, cardinality, determinant, or class-number value is postulated
inside these theorems; every such input remains an explicit hypothesis.
-/

namespace Elkies28.K28AB10ClassNumber

open K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat K28AB4TwoPrimarySplit

noncomputable section

/-- Under `Nat.card Presented = 2^20`, the literal presentation is the
elementary abelian two-group `(Fin 20 -> ZMod 2)`. -/
noncomputable def presentedEquivTwoPowOfCard
    (hcard : Nat.card Presented = 2 ^ 20) :
    Presented ≃+ (Fin 20 → ZMod 2) := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have htop : AddCommGroup.primaryComponent Presented 2 = ⊤ := by
    apply AddSubgroup.eq_top_of_card_eq
    rw [K28ActualModFourMath.literal_twoPrimary_card, hcard]
  let e : Presented ≃+ AddCommGroup.primaryComponent Presented 2 :=
    { toFun := fun x =>
        ⟨x, by
          rw [htop]
          exact AddSubgroup.mem_top x⟩
      invFun := fun x => (x : Presented)
      left_inv := fun x => rfl
      right_inv := fun x => Subtype.ext rfl
      map_add' := fun x y => rfl }
  exact e.trans K28ActualModFourMath.literal_twoPrimary_equiv

/-- Under the all-row relations and the cardinality `2^20`, the actual
presented map to the ordinary class group is injective. -/
theorem presentedToOrdinary_injective_of_raw_relations_and_presented_card
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hcard : Nat.card Presented = 2 ^ 20) :
    Function.Injective (K28AB2TwoPrimary.presentedToOrdinary hrows) := by
  intro x y hxy
  have hzero : K28AB2TwoPrimary.presentedToOrdinary hrows (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨v, hv⟩ := fullMatrixRelations.mkQ_surjective (x - y)
  have hzero' : K28AB2TwoPrimary.presentedToOrdinary hrows
      (fullMatrixRelations.mkQ v) = 0 := by
    rw [hv]
    exact hzero
  change K28AB2TwoPrimary.presentedToOrdinary hrows
    (Submodule.Quotient.mk v) = 0 at hzero'
  rw [K28AB4TwoPrimarySplit.presentedToOrdinary_mkQ hrows v] at hzero'
  have hvmem : v ∈ fullMatrixRelations := by
    rw [K28AB6IntegralKernel.fullMatrixRelations_eq_ker_of_raw_relations_and_presented_card
      hrows hcard]
    exact hzero'
  have hmk : fullMatrixRelations.mkQ v = 0 :=
    (Submodule.Quotient.mk_eq_zero fullMatrixRelations).mpr hvmem
  rw [hv] at hmk
  exact sub_eq_zero.mp hmk

/-- The literal presentation is additively equivalent to the ordinary class
group when it has cardinality `2^20` and the actual ordinary map is onto. -/
noncomputable def presentedEquivOrdinaryOfRawRelationsCardSurjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hcard : Nat.card Presented = 2 ^ 20)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    Presented ≃+ OrdinaryClassGroup28 :=
  AddEquiv.ofBijective (K28AB2TwoPrimary.presentedToOrdinary hrows)
    ⟨presentedToOrdinary_injective_of_raw_relations_and_presented_card hrows hcard,
      K28AB2TwoPrimary.presentedToOrdinary_surjective hrows hpi⟩

/-- The ordinary class group is elementary abelian of rank twenty, under the
presentation-cardinality and integral-generation hypotheses. -/
noncomputable def ordinaryClassGroup_equiv_twoPow_of_raw_relations_card_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hcard : Nat.card Presented = 2 ^ 20)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) :=
  (presentedEquivOrdinaryOfRawRelationsCardSurjective hrows hcard hpi).symm.trans
    (presentedEquivTwoPowOfCard hcard)

/-- The ordinary class-group cardinality is `2^20` under the same hypotheses. -/
theorem ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_card_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hcard : Nat.card Presented = 2 ^ 20)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    Nat.card OrdinaryClassGroup28 = 2 ^ 20 := by
  rw [← Nat.card_congr
    (presentedEquivOrdinaryOfRawRelationsCardSurjective hrows hcard hpi).toEquiv]
  exact hcard

/-- The true number-field class number is `2^20` under the same hypotheses. -/
theorem ordinary_classNumber_eq_two_pow_twenty_of_raw_relations_card_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hcard : Nat.card Presented = 2 ^ 20)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    NumberField.classNumber K28Cubic.K = 2 ^ 20 := by
  rw [← K28AnalyticClassNumber.natCard_ordinaryClassGroup]
  exact ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_card_surjective
    hrows hcard hpi

/-- Under all-row relations and mod-two generation, the actual retraction
kernel has odd order.  This is the genuine odd part left by the two-primary
structure theorem. -/
theorem ordinaryTwoPrimaryRetraction_ker_odd_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    Odd (Nat.card (K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows).ker) := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  letI : Fintype OrdinaryClassGroup28 := Fintype.ofFinite OrdinaryClassGroup28
  let r := K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows
  let D := r.ker
  letI : Fintype D := Fintype.ofFinite D
  have hnot : ¬ 2 ∣ Nat.card D := by
    intro hdvd
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd' : 2 ∣ Fintype.card D := by
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 hdvd'
    have hxne : x ≠ 0 := by
      intro hx0
      subst x
      simp at hx
    have hx2 : (2 : ℕ) • x = 0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
    let xC : OrdinaryClassGroup28 := x
    have hxC2 : (2 : ℕ) • xC = 0 := by
      simpa [xC] using congrArg Subtype.val hx2
    have hxCmem : xC ∈ AddCommGroup.primaryComponent OrdinaryClassGroup28 2 := by
      apply AddCommGroup.mem_primaryComponent.mpr
      refine ⟨1, ?_⟩
      rw [pow_one]
      exact hxC2
    obtain ⟨y, hy⟩ :=
      K28AB5ModTwoGeneration.ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective
        hrows hgen ⟨xC, hxCmem⟩
    have hy' : K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows y = xC := by
      exact congrArg Subtype.val hy
    have hxker : r xC = 0 := x.property
    have hry : r xC = y := by
      rw [← hy']
      exact K28AB4TwoPrimarySplit.twoPrimaryRetraction_leftInverse hrows y
    have hy0 : y = 0 := by
      rw [← hry, hxker]
    have hxC0 : xC = 0 := by
      have h := hy'
      rw [hy0, map_zero] at h
      exact h.symm
    apply hxne
    exact Subtype.ext hxC0
  have hEven : ¬ Even (Nat.card D) := by
    simpa [even_iff_two_dvd] using hnot
  exact Nat.not_even_iff_odd.mp hEven

/-- Without the presentation-cardinality hypothesis, mod-two generation still
determines the exact decomposition of the class group into the known
twenty-dimensional two-part and an explicitly odd-order remainder. -/
theorem ordinary_classNumber_eq_two_pow_twenty_mul_odd_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    ∃ m : ℕ, Odd m ∧ NumberField.classNumber K28Cubic.K = 2 ^ 20 * m := by
  let r := K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows
  let D := r.ker
  have hoddD :=
    ordinaryTwoPrimaryRetraction_ker_odd_of_raw_relations_and_modTwo_surjective hrows hgen
  have hF : Nat.card (Fin 20 → ZMod 2) = 2 ^ 20 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20 * Nat.card D := by
    rw [← K28AnalyticClassNumber.natCard_ordinaryClassGroup]
    calc
      Nat.card OrdinaryClassGroup28 =
          Nat.card ((Fin 20 → ZMod 2) × D) :=
        Nat.card_congr
          (K28AB4TwoPrimarySplit.ordinaryTwoPrimarySplit hrows).toEquiv
      _ = Nat.card (Fin 20 → ZMod 2) * Nat.card D := Nat.card_prod _ _
      _ = 2 ^ 20 * Nat.card D := by rw [hF]
  exact ⟨Nat.card D, hoddD, hclass⟩

#print sig presentedEquivTwoPowOfCard
#print sig presentedToOrdinary_injective_of_raw_relations_and_presented_card
#print sig presentedEquivOrdinaryOfRawRelationsCardSurjective
#print sig ordinaryClassGroup_equiv_twoPow_of_raw_relations_card_surjective
#print sig ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_card_surjective
#print sig ordinary_classNumber_eq_two_pow_twenty_of_raw_relations_card_surjective
#print sig ordinaryTwoPrimaryRetraction_ker_odd_of_raw_relations_and_modTwo_surjective
#print sig ordinary_classNumber_eq_two_pow_twenty_mul_odd_of_raw_relations_and_modTwo_surjective

#print axioms presentedEquivTwoPowOfCard
#print axioms presentedToOrdinary_injective_of_raw_relations_and_presented_card
#print axioms presentedEquivOrdinaryOfRawRelationsCardSurjective
#print axioms ordinaryClassGroup_equiv_twoPow_of_raw_relations_card_surjective
#print axioms ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_card_surjective
#print axioms ordinary_classNumber_eq_two_pow_twenty_of_raw_relations_card_surjective
#print axioms ordinaryTwoPrimaryRetraction_ker_odd_of_raw_relations_and_modTwo_surjective
#print axioms ordinary_classNumber_eq_two_pow_twenty_mul_odd_of_raw_relations_and_modTwo_surjective

assert_axioms_only presentedEquivTwoPowOfCard
  presentedToOrdinary_injective_of_raw_relations_and_presented_card
  presentedEquivOrdinaryOfRawRelationsCardSurjective
  ordinaryClassGroup_equiv_twoPow_of_raw_relations_card_surjective
  ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_card_surjective
  ordinary_classNumber_eq_two_pow_twenty_of_raw_relations_card_surjective
  ordinaryTwoPrimaryRetraction_ker_odd_of_raw_relations_and_modTwo_surjective
  ordinary_classNumber_eq_two_pow_twenty_mul_odd_of_raw_relations_and_modTwo_surjective

end
end Elkies28.K28AB10ClassNumber
