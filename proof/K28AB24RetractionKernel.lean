import K28AB4TwoPrimarySplit
import K28AB22ClassNumberValuation
import K28AnalyticClassNumber
import K28Audit.AxiomCheck

set_option maxRecDepth 1000000

/-!
# AB24: the actual retraction kernel and the ordinary class number

The split of the real ordinary class group by the actual retraction kernel
already gives

`OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) × (twoPrimaryRetraction hrows).ker`.

This module records the resulting exact class-number formula, its `2`-adic
valuation, and the equivalence between mod-two generation and oddness of that
actual retraction kernel.
-/

namespace Elkies28.K28AB24RetractionKernel

open K28IntegralKernelObstruction K28ModFourConsequence
open K28OrdinarySemanticCompat K28AB4TwoPrimarySplit

noncomputable section

/-- The real ordinary class number is `2^20` times the cardinality of the
actual retraction kernel. -/
theorem ordinary_classNumber_eq_two_pow_twenty_mul_retraction_ker_card
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    NumberField.classNumber K28Cubic.K =
      2 ^ 20 *
        Nat.card (K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows).ker := by
  let r := K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows
  let D := r.ker
  have hF : Nat.card (Fin 20 → ZMod 2) = 2 ^ 20 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  rw [← K28AnalyticClassNumber.natCard_ordinaryClassGroup]
  calc
    Nat.card OrdinaryClassGroup28 = Nat.card ((Fin 20 → ZMod 2) × D) :=
      Nat.card_congr (K28AB4TwoPrimarySplit.ordinaryTwoPrimarySplit hrows).toEquiv
    _ = Nat.card (Fin 20 → ZMod 2) * Nat.card D := Nat.card_prod _ _
    _ = 2 ^ 20 * Nat.card D := by rw [hF]

/-- Exact `2`-adic valuation of the ordinary class number in terms of the
actual retraction kernel. -/
theorem ordinary_classNumber_factorization_two_eq_twenty_add_retraction_ker_factorization
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    (NumberField.classNumber K28Cubic.K).factorization 2 =
      20 +
        (Nat.card (K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows).ker).factorization
          2 := by
  classical
  let D := (K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows).ker
  have hDne : Nat.card D ≠ 0 := by
    have hne : Nonempty D := ⟨0, by simp [D]⟩
    exact Nat.card_ne_zero.mpr ⟨hne, inferInstance⟩
  rw [ordinary_classNumber_eq_two_pow_twenty_mul_retraction_ker_card hrows]
  change (2 ^ 20 * Nat.card D).factorization 2 =
    20 + (Nat.card D).factorization 2
  have hfac : (2 ^ 20 * Nat.card D).factorization 2 =
      (2 ^ 20).factorization 2 + (Nat.card D).factorization 2 := by
    rw [Nat.factorization_mul (show (2 : ℕ) ^ 20 ≠ 0 by norm_num) hDne]
    simp
  rw [hfac, Nat.factorization_pow_self Nat.prime_two]

/-- Mod-two surjectivity of the real ordinary map is equivalent to oddness of
the actual retraction kernel. -/
theorem ordinaryPiModTwo_surjective_iff_retraction_ker_odd
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Surjective
        (K28OrdinarySemanticCompat.ordinaryPiModTwo
          K28OrdinaryPresentation.ordinaryPrime) ↔
      Odd (Nat.card (K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows).ker) := by
  classical
  let D := (K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows).ker
  have hDne : Nat.card D ≠ 0 := by
    have hne : Nonempty D := ⟨0, by simp [D]⟩
    exact Nat.card_ne_zero.mpr ⟨hne, inferInstance⟩
  constructor
  · intro hgen
    have hfac :=
      (K28AB22ClassNumberValuation.ordinaryPiModTwo_surjective_iff_classNumber_factorization_two
        hrows).mp hgen
    rw [ordinary_classNumber_factorization_two_eq_twenty_add_retraction_ker_factorization
      hrows] at hfac
    have hDfac : (Nat.card D).factorization 2 = 0 := by
      have hfac' : 20 + (Nat.card D).factorization 2 = 20 := by
        simpa [D] using hfac
      omega
    have hDnot2 : ¬ 2 ∣ Nat.card D := by
      intro hd
      have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hDne hd
      omega
    exact Nat.not_even_iff_odd.mp (by
      rw [even_iff_two_dvd]
      exact hDnot2)
  · intro hodd
    have hDfac : (Nat.card D).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hodd.not_two_dvd_nat
    have hfac : (NumberField.classNumber K28Cubic.K).factorization 2 = 20 := by
      rw [ordinary_classNumber_factorization_two_eq_twenty_add_retraction_ker_factorization
        hrows, hDfac, add_zero]
    exact
      (K28AB22ClassNumberValuation.ordinaryPiModTwo_surjective_iff_classNumber_factorization_two
        hrows).mpr hfac

#print sig ordinary_classNumber_eq_two_pow_twenty_mul_retraction_ker_card
#print sig ordinary_classNumber_factorization_two_eq_twenty_add_retraction_ker_factorization
#print sig ordinaryPiModTwo_surjective_iff_retraction_ker_odd

#print axioms ordinary_classNumber_eq_two_pow_twenty_mul_retraction_ker_card
#print axioms ordinary_classNumber_factorization_two_eq_twenty_add_retraction_ker_factorization
#print axioms ordinaryPiModTwo_surjective_iff_retraction_ker_odd

assert_axioms_only
  ordinary_classNumber_eq_two_pow_twenty_mul_retraction_ker_card
  ordinary_classNumber_factorization_two_eq_twenty_add_retraction_ker_factorization
  ordinaryPiModTwo_surjective_iff_retraction_ker_odd

end

end Elkies28.K28AB24RetractionKernel
