import K28AB21ModTwoGenerationIff
import K28AB5ModTwoGeneration
import K28AB16PresentationValuation
import K28AB18KernelAndEquiv
import K28AnalyticClassNumber
import K28Audit.AxiomCheck

/-!
# AB22: mod-two generation and the 2-adic valuation of the class number

Under all-row relations, the kernel of the actual presented map has odd
cardinality (AB18), while the presented quotient has exact `2`-adic valuation
twenty (AB16).  Consequently the class number has exact `2`-adic valuation
`20 + v₂(C / range f)`.

Combined with AB21 (mod-two generation is equivalent to `C / range f` having odd
order), this yields an all-row criterion:

`ordinaryPiModTwo` is surjective iff the real ordinary class number has exact
`2`-adic valuation twenty.

No determinant, global-index, class-number upper-bound, or integral-generation
hypothesis is used.
-/

namespace Elkies28.K28AB22ClassNumberValuation

open K28OrdinaryPresentation K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat

noncomputable section

/-- The exact `2`-adic valuation of the ordinary class group is twenty plus the
`2`-adic valuation of the range quotient of the actual presented map. -/
theorem classGroup_factorization_two_eq_twenty_add_range_quotient
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    (Nat.card OrdinaryClassGroup28).factorization 2 =
      20 + (Nat.card (OrdinaryClassGroup28 ⧸
        (K28AB2TwoPrimary.presentedToOrdinary hrows).range)).factorization 2 := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  let f := K28AB2TwoPrimary.presentedToOrdinary hrows
  let Q := OrdinaryClassGroup28 ⧸ f.range
  have hKodd : Odd (Nat.card f.ker) :=
    K28AB18KernelAndEquiv.presentedToOrdinary_ker_odd hrows
  have hPfac : (Nat.card Presented).factorization 2 = 20 :=
    K28AB16PresentationValuation.presented_card_factorization_two
  have hKne : Nat.card f.ker ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hHne : Nat.card f.range ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hQne : Nat.card Q ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hKfac : (Nat.card f.ker).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact hKodd.not_two_dvd_nat
  have hHfac : (Nat.card f.range).factorization 2 = 20 := by
    have hcardP : Nat.card f.ker * Nat.card f.range = Nat.card Presented :=
      AddSubgroup.card_ker_mul_card_range f
    have hfac : (Nat.card Presented).factorization 2 =
        (Nat.card f.ker).factorization 2 +
          (Nat.card f.range).factorization 2 := by
      rw [← hcardP, Nat.factorization_mul hKne hHne]
      simp
    rw [hPfac, hKfac] at hfac
    omega
  have hCfac : (Nat.card OrdinaryClassGroup28).factorization 2 =
      (Nat.card Q).factorization 2 + (Nat.card f.range).factorization 2 := by
    have hcardC : Nat.card OrdinaryClassGroup28 =
        Nat.card Q * Nat.card f.range := by
      simpa [Q, f] using
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
    rw [hcardC, Nat.factorization_mul hQne hHne]
    simp
  rw [hCfac, hHfac]
  exact add_comm _ _

/-- Mod-two generation of the ordinary class group is equivalent to its
cardinality having exact `2`-adic valuation twenty. -/
theorem ordinaryPiModTwo_surjective_iff_card_factorization_two
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Surjective
        (K28OrdinarySemanticCompat.ordinaryPiModTwo
          K28OrdinaryPresentation.ordinaryPrime) ↔
      (Nat.card OrdinaryClassGroup28).factorization 2 = 20 := by
  classical
  letI : Finite Presented := K28ActualModFourMath.finite_literal
  let f := K28AB2TwoPrimary.presentedToOrdinary hrows
  constructor
  · intro hgen
    have hclass :=
      K28AB5ModTwoGeneration.ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective
        hrows hgen
    rwa [K28AnalyticClassNumber.natCard_ordinaryClassGroup]
  · intro hCfac
    have hCfac' := classGroup_factorization_two_eq_twenty_add_range_quotient hrows
    rw [hCfac'] at hCfac
    have hQfac : (Nat.card (OrdinaryClassGroup28 ⧸ f.range)).factorization 2 = 0 := by
      change (Nat.card (OrdinaryClassGroup28 ⧸
        (K28AB2TwoPrimary.presentedToOrdinary hrows).range)).factorization 2 = 0
      omega
    have hQne : Nat.card (OrdinaryClassGroup28 ⧸ f.range) ≠ 0 :=
      Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
    have hQnot2 : ¬ 2 ∣ Nat.card (OrdinaryClassGroup28 ⧸ f.range) := by
      intro hd
      have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hQne hd
      omega
    have hQodd : Odd (Nat.card (OrdinaryClassGroup28 ⧸ f.range)) :=
      Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hQnot2)
    exact (K28AB21ModTwoGenerationIff.ordinaryPiModTwo_surjective_iff_range_quotient_odd
      hrows).mpr hQodd

/-- Mod-two generation is equivalent to the real ordinary class number having
exact `2`-adic valuation twenty. -/
theorem ordinaryPiModTwo_surjective_iff_classNumber_factorization_two
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Surjective
        (K28OrdinarySemanticCompat.ordinaryPiModTwo
          K28OrdinaryPresentation.ordinaryPrime) ↔
      (NumberField.classNumber K28Cubic.K).factorization 2 = 20 := by
  rw [← K28AnalyticClassNumber.natCard_ordinaryClassGroup]
  exact ordinaryPiModTwo_surjective_iff_card_factorization_two hrows

#print sig classGroup_factorization_two_eq_twenty_add_range_quotient
#print sig ordinaryPiModTwo_surjective_iff_card_factorization_two
#print sig ordinaryPiModTwo_surjective_iff_classNumber_factorization_two
#print axioms classGroup_factorization_two_eq_twenty_add_range_quotient
#print axioms ordinaryPiModTwo_surjective_iff_card_factorization_two
#print axioms ordinaryPiModTwo_surjective_iff_classNumber_factorization_two
assert_axioms_only
  classGroup_factorization_two_eq_twenty_add_range_quotient
  ordinaryPiModTwo_surjective_iff_card_factorization_two
  ordinaryPiModTwo_surjective_iff_classNumber_factorization_two

end

end Elkies28.K28AB22ClassNumberValuation
