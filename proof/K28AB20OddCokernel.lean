import K28AB4TwoPrimarySplit
import K28AB18KernelAndEquiv
import K28Audit.AxiomCheck

/-!
# AB20: odd kernel and odd range quotient of the actual presented map

Under all-row relations, AB18 proves that the kernel of the actual presented
map `Presented →+ OrdinaryClassGroup28` has odd cardinality.  In this module we
add the complementary statement: under mod-two generation of the ordinary
class group, the quotient by the range of the actual presented map also has odd
cardinality.  Thus the only remaining discrepancy between the signed
presentation and the real ordinary class group is invisible to the mod-two
quotient.

We also record the exact cardinality identity
`|Presented| * |C / range f| = |C| * |ker f|` for the actual presented map.
No integral generation, presentation cardinality, global-index, determinant, or
class-number upper-bound hypothesis is assumed.
-/

namespace Elkies28.K28AB20OddCokernel

open K28OrdinaryPresentation K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat

noncomputable section

/-- A finite additive group on which doubling is surjective has odd order. -/
private theorem odd_card_of_double_surjective
    {D : Type*} [AddCommGroup D] [Finite D]
    (hdbl : ∀ d : D, ∃ e : D, (2 : ℕ) • e = d) :
    Odd (Nat.card D) := by
  classical
  letI : Fintype D := Fintype.ofFinite D
  have hdbl_surj : Function.Surjective (fun d : D => (2 : ℕ) • d) := by
    intro d
    exact hdbl d
  have hnot : ¬ 2 ∣ Nat.card D := by
    intro htwo
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdvd : 2 ∣ Fintype.card D := by
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 hdvd
    have hxne : x ≠ 0 := by
      intro hx0
      subst x
      simp at hx
    have hx2 : (2 : ℕ) • x = 0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hx]
    have hdbl_inj : Function.Injective (fun d : D => (2 : ℕ) • d) :=
      Finite.injective_iff_surjective.mpr hdbl_surj
    have hxzero : x = 0 := by
      apply hdbl_inj
      simpa using hx2
    exact hxne hxzero
  have hEven : ¬ Even (Nat.card D) := by
    simpa [even_iff_two_dvd] using hnot
  exact Nat.not_even_iff_odd.mp hEven

/-- If a homomorphism into a finite additive group is surjective modulo the
doubling subgroup, then the quotient by its range has odd order. -/
private theorem quotient_range_odd_of_modTwo_surjective
    {P C : Type*} [AddCommGroup P] [Finite P] [AddCommGroup C] [Finite C]
    (f : P →+ C)
    (hmod : Function.Surjective
      (fun p : P => ClassRankMatrix.modTwoQuot C (f p))) :
    Odd (Nat.card (C ⧸ f.range)) := by
  classical
  let H : AddSubgroup C := f.range
  have hcover : ∀ c : C, ∃ p : P, ∃ u : C, c = f p + (2 : ℕ) • u := by
    intro c
    obtain ⟨p, hp⟩ := hmod (ClassRankMatrix.modTwoQuot C c)
    have hp' : ClassRankMatrix.modTwoQuot C (f p) =
        ClassRankMatrix.modTwoQuot C c := hp
    have h0 : ClassRankMatrix.modTwoQuot C (c - f p) = 0 := by
      rw [map_sub, hp', sub_self]
    have h0' : QuotientAddGroup.mk'
        (TwoRankQuotient.twoMap C).range (c - f p) = 0 := by
      simpa only [ClassRankMatrix.modTwoQuot_apply] using h0
    have hmem : c - f p ∈ (TwoRankQuotient.twoMap C).range := by
      exact (QuotientAddGroup.eq_zero_iff (c - f p)).mp h0'
    obtain ⟨u, hu⟩ := hmem
    have hu2 : (2 : ℕ) • u = c - f p := by
      simpa [TwoRankQuotient.twoMap_apply] using hu
    refine ⟨p, u, ?_⟩
    rw [hu2]
    abel
  have hDdouble : ∀ d : C ⧸ H, ∃ e : C ⧸ H, (2 : ℕ) • e = d := by
    intro d
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective H d
    obtain ⟨p, u, hcu⟩ := hcover c
    refine ⟨QuotientAddGroup.mk' H u, ?_⟩
    rw [← hc, ← map_nsmul]
    rw [hcu, map_add]
    have hpzero : QuotientAddGroup.mk' H (f p) = 0 := by
      exact (QuotientAddGroup.eq_zero_iff (f p)).mpr ⟨p, rfl⟩
    rw [hpzero, zero_add]
  exact odd_card_of_double_surjective hDdouble

/-- The exact cardinality identity relating the presentation kernel and the
range quotient for the actual presented map. -/
private theorem card_mul_quotient_card_eq_card_mul_ker_card
    {P C : Type*} [AddCommGroup P] [Finite P] [AddCommGroup C] [Finite C]
    (f : P →+ C) :
    Nat.card P * Nat.card (C ⧸ f.range) =
      Nat.card C * Nat.card f.ker := by
  have hP := AddSubgroup.card_ker_mul_card_range f
  have hC := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  rw [← hP, hC]
  ring

/-- Under all-row relations and mod-two generation, the quotient by the range
of the actual presented map has odd cardinality. -/
theorem presentedToOrdinary_range_quotient_odd
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    Odd (Nat.card (OrdinaryClassGroup28 ⧸
      (K28AB2TwoPrimary.presentedToOrdinary hrows).range)) := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  have hsurj : Function.Surjective
      (K28AB4TwoPrimarySplit.twoPrimaryModTwo hrows) := by
    have hrange : Set.range (K28AB4TwoPrimarySplit.twoPrimaryModTwo hrows) =
        Set.univ := by
      rw [K28AB4TwoPrimarySplit.range_twoPrimaryModTwo_eq_range_ordinaryPiModTwo_of_raw_relations
        hrows]
      exact Set.range_eq_univ.mpr hgen
    exact Set.range_eq_univ.mp hrange
  have hmod : Function.Surjective (fun p : Presented =>
      ClassRankMatrix.modTwoQuot OrdinaryClassGroup28
        (K28AB2TwoPrimary.presentedToOrdinary hrows p)) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    refine ⟨(x : Presented), ?_⟩
    have hx' : ClassRankMatrix.modTwoQuot OrdinaryClassGroup28
        (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows x) = y := by
      rw [← K28AB4TwoPrimarySplit.twoPrimaryModTwo_apply hrows x]
      exact hx
    simpa only [K28AB4TwoPrimarySplit.twoPrimaryToOrdinary_apply] using hx'
  exact quotient_range_odd_of_modTwo_surjective
    (K28AB2TwoPrimary.presentedToOrdinary hrows) hmod

/-- The exact cardinality identity for the actual presented map. -/
theorem presented_card_mul_range_quotient_card_eq_class_card_mul_ker_card
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Nat.card Presented * Nat.card (OrdinaryClassGroup28 ⧸
        (K28AB2TwoPrimary.presentedToOrdinary hrows).range) =
      Nat.card OrdinaryClassGroup28 *
        Nat.card (K28AB2TwoPrimary.presentedToOrdinary hrows).ker := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  exact card_mul_quotient_card_eq_card_mul_ker_card
    (K28AB2TwoPrimary.presentedToOrdinary hrows)

/-- Both the kernel and the range quotient of the actual presented map have odd
cardinality under all-row relations and mod-two generation. -/
theorem presentedToOrdinary_ker_and_range_quotient_odd
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)) :
    Odd (Nat.card (K28AB2TwoPrimary.presentedToOrdinary hrows).ker) ∧
      Odd (Nat.card (OrdinaryClassGroup28 ⧸
        (K28AB2TwoPrimary.presentedToOrdinary hrows).range)) :=
  ⟨K28AB18KernelAndEquiv.presentedToOrdinary_ker_odd hrows,
    presentedToOrdinary_range_quotient_odd hrows hgen⟩

#print sig presentedToOrdinary_range_quotient_odd
#print sig presented_card_mul_range_quotient_card_eq_class_card_mul_ker_card
#print sig presentedToOrdinary_ker_and_range_quotient_odd
#print axioms presentedToOrdinary_range_quotient_odd
#print axioms presented_card_mul_range_quotient_card_eq_class_card_mul_ker_card
#print axioms presentedToOrdinary_ker_and_range_quotient_odd
assert_axioms_only presentedToOrdinary_range_quotient_odd
  presented_card_mul_range_quotient_card_eq_class_card_mul_ker_card
  presentedToOrdinary_ker_and_range_quotient_odd

end

end Elkies28.K28AB20OddCokernel
