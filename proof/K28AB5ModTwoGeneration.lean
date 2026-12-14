import K28AB2TwoPrimary
import K28AB3ModTwoExact
import K28AB4TwoPrimarySplit
import K28HiddenDimension
import K28OddPrimaryClosure
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB5: mod-two generation of the actual ordinary presentation

This module lowers the ordinary-surjectivity premise of AB2 to the real mod-two
generation premise `hgen`.  Under the actual row relations `hrows` and `hgen`,
the real ordinary two-rank is twenty, the hidden quadratic character space is
zero, the actual presented two-primary map is surjective, the real two-primary
component has exponent two and cardinality `2^20`, and it is isomorphic to
`Fin 20 → ZMod 2`.  No integral generation, presentation cardinality, global
index, class-number value, odd-primary conclusion, or GRH/ERH assumption is
used.
-/

namespace Elkies28.K28AB5ModTwoGeneration

open K28OrdinarySemanticCompat K28IntegralKernelObstruction K28ModFourConsequence

noncomputable section

/-- Under the actual row relations and real mod-two generation, the ordinary
two-rank is exactly twenty. -/
theorem ordinary_twoRank_eq_twenty_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    ClassCount.twoRank OrdinaryClassGroup28 = 20 := by
  letI : Fintype OrdinaryClassGroup28 := Fintype.ofFinite OrdinaryClassGroup28
  have hrange :=
    K28AB3ModTwoExact.ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations hrows
  have htop :
      LinearMap.range (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime) = ⊤ :=
    LinearMap.range_eq_top.mpr hgen
  rw [htop, finrank_top] at hrange
  exact (TwoRankQuotient.finrank_quotient_range_eq_twoRank OrdinaryClassGroup28).symm.trans
    hrange

/-- Under the same premises there are no hidden quadratic characters. -/
theorem hiddenDim_eq_zero_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    Elkies28.K28HiddenCharacterBasis.hiddenDim = 0 :=
  K28HiddenDimension.hiddenDim_eq_zero_of_surjective hgen

/-- A mod-two surjection from an exponent-two source contains the entire
two-primary component of a finite target in its range. -/
private theorem exists_preimage_of_mem_twoPrimary
    {P C : Type*} [AddCommGroup P] [Finite P] [AddCommGroup C] [Finite C]
    (i : P →+ C)
    (hP2 : ∀ x : P, (2 : ℕ) • x = 0)
    (hmod : Function.Surjective fun x : P =>
      ClassRankMatrix.modTwoQuot C (i x)) :
    ∀ c : AddCommGroup.primaryComponent C 2, ∃ p : P, i p = (c : C) := by
  intro c
  let S : AddSubgroup C := i.range
  let T : AddSubgroup C := (TwoRankQuotient.twoMap C).range
  have hS2 : ∀ s ∈ S, (2 : ℕ) • s = 0 := by
    rintro s ⟨p, rfl⟩
    change (2 : ℕ) • i p = 0
    rw [← map_nsmul, hP2 p, map_zero]
  have hcover : ∀ d : C, ∃ s ∈ S, ∃ t ∈ T, d = s + t := by
    intro d
    obtain ⟨p, hp⟩ := hmod (ClassRankMatrix.modTwoQuot C d)
    change ClassRankMatrix.modTwoQuot C (i p) =
      ClassRankMatrix.modTwoQuot C d at hp
    have hmem : d - i p ∈ T := by
      have hzero : ClassRankMatrix.modTwoQuot C (d - i p) = 0 := by
        rw [map_sub, hp, sub_self]
      rw [ClassRankMatrix.modTwoQuot_apply] at hzero
      exact (QuotientAddGroup.eq_zero_iff (d - i p)).mp hzero
    refine ⟨i p, ⟨p, rfl⟩, d - i p, hmem, ?_⟩
    abel
  let dblT : T →+ T :=
    { toFun := fun t =>
        ⟨(2 : ℕ) • (t : C), T.nsmul_mem t.property 2⟩
      map_zero' := by
        apply Subtype.ext
        change (2 : ℕ) • ((0 : T) : C) = ((0 : T) : C)
        simp
      map_add' := by
        intro a b
        apply Subtype.ext
        change (2 : ℕ) • ((a : C) + (b : C)) =
          (2 : ℕ) • (a : C) + (2 : ℕ) • (b : C)
        exact nsmul_add (a : C) (b : C) 2 }
  have hdbl_surj : Function.Surjective dblT := by
    intro t
    obtain ⟨u, hu⟩ := t.property
    obtain ⟨s, hsS, r, hrT, hsu⟩ := hcover u
    refine ⟨⟨r, hrT⟩, ?_⟩
    apply Subtype.ext
    change (2 : ℕ) • r = (t : C)
    rw [← hu]
    change (2 : ℕ) • r = (2 : ℕ) • u
    rw [hsu, smul_add, hS2 s hsS, zero_add]
  have hdbl_inj : Function.Injective dblT :=
    Finite.injective_iff_surjective.mpr hdbl_surj
  have hpow : ∀ k : ℕ, ∀ t : T, (2 : ℕ) ^ k • (t : C) = 0 → t = 0 := by
    intro k
    induction k with
    | zero =>
        intro t ht
        apply Subtype.ext
        change (t : C) = 0
        simpa only [pow_zero, one_nsmul] using ht
    | succ k ih =>
        intro t ht
        let u : T := ⟨(2 : ℕ) ^ k • (t : C), T.nsmul_mem t.property (2 ^ k)⟩
        have hzero : dblT u = 0 := by
          apply Subtype.ext
          change (2 : ℕ) • ((2 : ℕ) ^ k • (t : C)) = (0 : C)
          rw [← mul_nsmul, ← pow_succ, ht]
        have hu0 : u = 0 := hdbl_inj (by simpa using hzero)
        have hku : (2 : ℕ) ^ k • (t : C) = 0 := by
          simpa [u] using congrArg Subtype.val hu0
        exact ih t hku
  have hT_inter : ∀ t : C, t ∈ T →
      t ∈ AddCommGroup.primaryComponent C 2 → t = 0 := by
    intro t htT htC
    let tT : T := ⟨t, htT⟩
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp htC
    have h0 : (2 : ℕ) ^ k • (tT : C) = 0 := by simpa using hk
    have ht0 : tT = 0 := hpow k tT h0
    exact congrArg Subtype.val ht0
  obtain ⟨s, hsS, t, htT, hct⟩ := hcover (c : C)
  obtain ⟨p, hp⟩ := hsS
  subst s
  have hip2 : i p ∈ AddCommGroup.primaryComponent C 2 := by
    apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨1, ?_⟩
    rw [pow_one, ← map_nsmul, hP2 p, map_zero]
  have htC : t ∈ AddCommGroup.primaryComponent C 2 := by
    have hct' : t = (c : C) - i p := by
      rw [hct]
      abel
    rw [hct']
    exact (AddCommGroup.primaryComponent C 2).sub_mem c.property hip2
  have ht0 : t = 0 := hT_inter t htT htC
  refine ⟨p, ?_⟩
  rw [hct, ht0, add_zero]

/-- The actual presented two-primary map is surjective from the real row
relations and real mod-two generation alone. -/
theorem ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    Function.Surjective (K28AB2TwoPrimary.ordinaryTwoPrimaryMap hrows) := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  letI : Fintype Presented := Fintype.ofFinite Presented
  have hmod : Function.Surjective
      (K28AB4TwoPrimarySplit.twoPrimaryModTwo hrows) := by
    have hrange : Set.range (K28AB4TwoPrimarySplit.twoPrimaryModTwo hrows) = Set.univ := by
      rw [K28AB4TwoPrimarySplit.range_twoPrimaryModTwo_eq_range_ordinaryPiModTwo_of_raw_relations
        hrows]
      exact Set.range_eq_univ.mpr hgen
    exact Set.range_eq_univ.mp hrange
  have hpre := exists_preimage_of_mem_twoPrimary
    (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows)
    (K28AB2TwoPrimary.presented_twoPrimary_exp_two) hmod
  intro c
  obtain ⟨p, hp⟩ := hpre c
  exact ⟨p, Subtype.ext hp⟩

/-- Under the same two premises, the real ordinary two-primary component has
exponent two. -/
theorem ordinary_twoPrimary_exp_two_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime))
    (x : AddCommGroup.primaryComponent OrdinaryClassGroup28 2) :
    (2 : ℕ) • x = 0 := by
  obtain ⟨y, rfl⟩ :=
    ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective hrows hgen x
  rw [← map_nsmul, K28AB2TwoPrimary.presented_twoPrimary_exp_two, map_zero]

/-- Under the same two premises, the real ordinary two-primary component has
cardinality `2^20`. -/
theorem ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) = 2 ^ 20 := by
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hsurj :=
    ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective hrows hgen
  have hupper : Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) ≤
      2 ^ 20 := by
    calc
      _ ≤ Nat.card (AddCommGroup.primaryComponent Presented 2) :=
        Nat.card_le_card_of_surjective (K28AB2TwoPrimary.ordinaryTwoPrimaryMap hrows)
          hsurj
      _ = 2 ^ 20 := K28ActualModFourMath.literal_twoPrimary_card
  have hinj := K28AB4TwoPrimarySplit.ordinaryTwoPrimaryMap_injective hrows
  have hlower : 2 ^ 20 ≤
      Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) := by
    have hc := Nat.card_le_card_of_injective
      (K28AB2TwoPrimary.ordinaryTwoPrimaryMap hrows) hinj
    rw [K28ActualModFourMath.literal_twoPrimary_card] at hc
    exact hc
  exact Nat.le_antisymm hupper hlower

/-- Complete structure of the real ordinary two-primary component under only
the real row relations and mod-two generation. -/
noncomputable def ordinary_twoPrimary_equiv_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    AddCommGroup.primaryComponent OrdinaryClassGroup28 2 ≃+ (Fin 20 → ZMod 2) :=
  K28OddPrimaryClosure.elementaryAddEquivOfCard
    (ordinary_twoPrimary_exp_two_of_raw_relations_and_modTwo_surjective hrows hgen)
    (ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective hrows hgen)

/-- The quotient of a finite additive group by its two-primary component has
odd order. -/
private theorem not_two_dvd_card_quotient_primaryComponent
    {G : Type*} [AddCommGroup G] [Finite G] :
    ¬ 2 ∣ Nat.card (G ⧸ AddCommGroup.primaryComponent G 2) := by
  intro htwo
  let H := AddCommGroup.primaryComponent G 2
  letI : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hdvd : 2 ∣ Fintype.card (G ⧸ H) := by
    rw [← Nat.card_eq_fintype_card]
    exact htwo
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card 2 hdvd
  have hqne : q ≠ 0 := by
    intro hq0
    subst q
    simp at hq
  have hq2 : (2 : ℕ) • q = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hq]
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective H q
  have hc2 : (2 : ℕ) • c ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff ((2 : ℕ) • c)).mp
    change (2 : ℕ) • (QuotientAddGroup.mk' H c) = 0
    rw [hc]
    exact hq2
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hc2
  have hcH : c ∈ H := by
    apply AddCommGroup.mem_primaryComponent.mpr
    refine ⟨k + 1, ?_⟩
    rw [pow_succ]
    simpa [smul_smul] using hk
  have hq0 : q = 0 := by
    rw [← hc]
    exact (QuotientAddGroup.eq_zero_iff c).mpr hcH
  exact hqne hq0

/-- The two-primary component of a finite additive group has order `2^n` if
and only if the `2`-adic valuation of the group order is `n`. -/
private theorem factorization_two_card_of_primaryComponent_card
    {G : Type*} [AddCommGroup G] [Finite G] {n : ℕ}
    (hc : Nat.card (AddCommGroup.primaryComponent G 2) = 2 ^ n) :
    (Nat.card G).factorization 2 = n := by
  let H := AddCommGroup.primaryComponent G 2
  let Q := G ⧸ H
  have hQne : Nat.card Q ≠ 0 := by
    exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hQndvd : ¬ 2 ∣ Nat.card Q := not_two_dvd_card_quotient_primaryComponent
  have hQfac : (Nat.card Q).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hQndvd
  have hpowne : 2 ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpowfac : (2 ^ n).factorization 2 = n :=
    Nat.factorization_pow_self Nat.prime_two
  have hcard : Nat.card G = Nat.card Q * 2 ^ n := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    change Nat.card G = Nat.card (G ⧸ H) * Nat.card H at h
    rw [show Nat.card H = 2 ^ n from hc] at h
    exact h
  have hfac : (Nat.card G).factorization 2 =
      (Nat.card Q).factorization 2 + (2 ^ n).factorization 2 := by
    rw [hcard, Nat.factorization_mul hQne hpowne]
    simp
  calc
    (Nat.card G).factorization 2 =
        (Nat.card Q).factorization 2 + (2 ^ n).factorization 2 := hfac
    _ = 0 + n := by rw [hQfac, hpowfac]
    _ = n := zero_add n

/-- The real number-field class number has exact `2`-adic valuation twenty
under the real row relations and real mod-two generation. -/
theorem ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    (NumberField.classNumber K28Cubic.K).factorization 2 = 20 := by
  have hc := ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective hrows hgen
  have hfac := factorization_two_card_of_primaryComponent_card
    (G := OrdinaryClassGroup28) hc
  have hcard : Nat.card OrdinaryClassGroup28 = NumberField.classNumber K28Cubic.K := by
    simp [OrdinaryClassGroup28, NumberField.classNumber, Nat.card_eq_fintype_card]
  rwa [hcard] at hfac

/-- The same exact valuation gives the divisibility `2^20 ∣ h`. -/
theorem ordinary_classNumber_two_pow_dvd_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    2 ^ 20 ∣ NumberField.classNumber K28Cubic.K := by
  have hfac :=
    ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective hrows hgen
  exact (Nat.prime_two.pow_dvd_iff_le_factorization
    (NumberField.classNumber_ne_zero K28Cubic.K)).mpr (by rw [hfac])

/-- The same exact valuation excludes the next power of two. -/
theorem ordinary_classNumber_not_two_pow_succ_dvd_of_raw_relations_and_modTwo_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    ¬ 2 ^ 21 ∣ NumberField.classNumber K28Cubic.K := by
  have hfac :=
    ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective hrows hgen
  intro hd
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization
    (NumberField.classNumber_ne_zero K28Cubic.K)).mp hd
  rw [hfac] at hle
  omega

#print sig ordinary_twoRank_eq_twenty_of_raw_relations_and_modTwo_surjective
#print sig hiddenDim_eq_zero_of_raw_relations_and_modTwo_surjective
#print sig ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective
#print sig ordinary_twoPrimary_exp_two_of_raw_relations_and_modTwo_surjective
#print sig ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective
#print sig ordinary_twoPrimary_equiv_of_raw_relations_and_modTwo_surjective
#print sig ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective
#print sig ordinary_classNumber_two_pow_dvd_of_raw_relations_and_modTwo_surjective
#print sig ordinary_classNumber_not_two_pow_succ_dvd_of_raw_relations_and_modTwo_surjective

#print axioms ordinary_twoRank_eq_twenty_of_raw_relations_and_modTwo_surjective
#print axioms hiddenDim_eq_zero_of_raw_relations_and_modTwo_surjective
#print axioms ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective
#print axioms ordinary_twoPrimary_exp_two_of_raw_relations_and_modTwo_surjective
#print axioms ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective
#print axioms ordinary_twoPrimary_equiv_of_raw_relations_and_modTwo_surjective
#print axioms ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective
#print axioms ordinary_classNumber_two_pow_dvd_of_raw_relations_and_modTwo_surjective
#print axioms ordinary_classNumber_not_two_pow_succ_dvd_of_raw_relations_and_modTwo_surjective

assert_axioms_only
  ordinary_twoRank_eq_twenty_of_raw_relations_and_modTwo_surjective
  hiddenDim_eq_zero_of_raw_relations_and_modTwo_surjective
  ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective
  ordinary_twoPrimary_exp_two_of_raw_relations_and_modTwo_surjective
  ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective
  ordinary_twoPrimary_equiv_of_raw_relations_and_modTwo_surjective
  ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective
  ordinary_classNumber_two_pow_dvd_of_raw_relations_and_modTwo_surjective
  ordinary_classNumber_not_two_pow_succ_dvd_of_raw_relations_and_modTwo_surjective

end

end Elkies28.K28AB5ModTwoGeneration
