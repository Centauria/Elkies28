import K28DyadicRelation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An exact dyadic subcertificate for the K28 BDF sum

This file certifies the seventeen prime-power terms arising from the genuine
maximal-order prime `dyadicThetaPrime`, whose absolute norm is two.  The
threshold is the literal `200440`; every coefficient is a real number, and the
final comparison is with an exact rational.  This is only a partial term sum.
It does not assert the full BDF inequality or any class-group generation.
-/

open NumberField IsDedekindDomain
open scoped NumberField
open Elkies28.K28DyadicRelation

namespace Elkies28.K28BDFDyadicCertificate

noncomputable section

/-- The threshold used by the K28 BDF computation. -/
def threshold : ℕ := 200440

/-- One BDF prime-ideal-power summand, with `N` the prime ideal norm and `q`
the norm of the current power. -/
def bdfPrimePowerTerm (T N q : ℕ) : ℝ :=
  2 * Real.log N / Real.sqrt q * (1 - Real.log q / Real.log T)

/-- The literal norm of the accepted genuine maximal-order dyadic prime. -/
def dyadicNorm : ℕ := dyadicThetaPrime.asIdeal.absNorm

theorem dyadicNorm_eq_two : dyadicNorm = 2 := by
  exact Elkies28.K28DyadicRelation.absNorm_dyadicThetaIdeal

/-- Exactly the exponents `m` with `1 ≤ m` and `2^m < 200440`. -/
def dyadicExponents : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

/-- The actual finite real sum of all seventeen BDF prime-power terms for the
specified genuine prime, with no numerical approximation in its definition. -/
def dyadicPrimePowerSum : ℝ :=
  (dyadicExponents.map (fun m ↦
    bdfPrimePowerTerm threshold dyadicNorm (dyadicNorm ^ m))).sum

/-- Completeness of the exponent range: there are no omitted positive powers
below the strict BDF cutoff, and no extra powers at or above it. -/
theorem mem_dyadicExponents_iff (m : ℕ) :
    m ∈ dyadicExponents ↔ 0 < m ∧ 2 ^ m < threshold := by
  simp only [dyadicExponents, List.mem_cons, List.not_mem_nil, or_false, threshold]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl) <;> norm_num
  · rintro ⟨hm, hlt⟩
    have hm18 : m < 18 := by
      by_contra h
      have h18 : 18 ≤ m := by omega
      have hpow : 2 ^ 18 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h18
      norm_num at hpow hlt
      omega
    interval_cases m <;> norm_num

/-- Rational lower endpoint for `log 2`. -/
def logTwoLower : ℝ := 6931471803 / 10000000000

/-- Rational upper endpoint for `log 2`. -/
def logTwoUpper : ℝ := 6931471808 / 10000000000

/-- A rational lower endpoint for `log 200440`, obtained from
`3 * 2^16 ≤ 200440`. -/
def logThresholdLower : ℝ := 17 * logTwoLower + 1 / 3

theorem logTwoLower_lt_log_two : logTwoLower < Real.log 2 := by
  have h := Real.log_two_gt_d9
  norm_num [logTwoLower] at h ⊢
  exact h

theorem log_two_lt_logTwoUpper : Real.log 2 < logTwoUpper := by
  have h := Real.log_two_lt_d9
  norm_num [logTwoUpper] at h ⊢
  exact h

theorem logTwoLower_pos : 0 < logTwoLower := by
  norm_num [logTwoLower]

theorem logThresholdLower_pos : 0 < logThresholdLower := by
  norm_num [logThresholdLower, logTwoLower]

theorem logTwoLower_add_third_le_log_three :
    logTwoLower + 1 / 3 ≤ Real.log 3 := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (3 / 2 : ℝ)) (by norm_num)
  have hdiv : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl := logTwoLower_lt_log_two
  rw [hdiv] at h
  norm_num at h
  linarith

theorem logThresholdLower_le_log_threshold :
    logThresholdLower ≤ Real.log threshold := by
  have hmono : Real.log (196608 : ℝ) ≤ Real.log threshold := by
    apply Real.log_le_log (by norm_num)
    norm_num [threshold]
  have hcalc : Real.log (196608 : ℝ) = 16 * Real.log 2 + Real.log 3 := by
    rw [show (196608 : ℝ) = 3 * 2 ^ 16 by norm_num,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    ring
  have h3 := logTwoLower_add_third_le_log_three
  have hl := logTwoLower_lt_log_two.le
  unfold logThresholdLower
  rw [hcalc] at hmono
  linarith

/-- An upper rational/partially-rational denominator for `sqrt (2^m)`.  At
odd exponents the elementary bound `sqrt 2 ≤ 3/2` is used. -/
def dyadicSqrtUpper (m : ℕ) : ℝ :=
  if m % 2 = 0 then 2 ^ (m / 2) else 2 ^ (m / 2) * (3 / 2)

/-- The rational minorant actually summed by the finite certificate. -/
def dyadicLowerTerm (m : ℕ) : ℝ :=
  2 * logTwoLower / dyadicSqrtUpper m *
    (1 - (m : ℝ) * logTwoUpper / logThresholdLower)

/-- The exact rational sum of the seventeen minorants. -/
def dyadicCertifiedSum : ℝ := (dyadicExponents.map dyadicLowerTerm).sum

theorem sqrt_two_le_three_halves : Real.sqrt 2 ≤ 3 / 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem sqrt_two_pow_even (k : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * k)) = 2 ^ k := by
  rw [show 2 * k = k * 2 by omega, pow_mul, Real.sqrt_sq]
  positivity

theorem sqrt_two_pow_odd (k : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * k + 1)) = 2 ^ k * Real.sqrt 2 := by
  rw [pow_add, show 2 * k = k * 2 by omega, pow_mul, pow_one,
    Real.sqrt_mul (by positivity), Real.sqrt_sq]
  positivity

theorem dyadicSqrtUpper_pos (m : ℕ) : 0 < dyadicSqrtUpper m := by
  unfold dyadicSqrtUpper
  split_ifs <;> positivity

theorem sqrt_two_pow_le_dyadicSqrtUpper (m : ℕ) :
    Real.sqrt ((2 : ℝ) ^ m) ≤ dyadicSqrtUpper m := by
  by_cases hm : m % 2 = 0
  · have hmform : m = 2 * (m / 2) := by omega
    calc
      Real.sqrt ((2 : ℝ) ^ m) = Real.sqrt ((2 : ℝ) ^ (2 * (m / 2))) := by
        rw [← hmform]
      _ = 2 ^ (m / 2) := sqrt_two_pow_even _
      _ ≤ dyadicSqrtUpper m := by rw [dyadicSqrtUpper, if_pos hm]
  · have hmod : m % 2 = 1 := by omega
    have hmform : m = 2 * (m / 2) + 1 := by omega
    calc
      Real.sqrt ((2 : ℝ) ^ m) = Real.sqrt ((2 : ℝ) ^ (2 * (m / 2) + 1)) := by
        rw [← hmform]
      _ = 2 ^ (m / 2) * Real.sqrt 2 := sqrt_two_pow_odd _
      _ ≤ 2 ^ (m / 2) * (3 / 2) := by gcongr; exact sqrt_two_le_three_halves
      _ ≤ dyadicSqrtUpper m := by rw [dyadicSqrtUpper, if_neg hm]

theorem two_pow_log_ratio_le (m : ℕ) :
    (m : ℝ) * Real.log 2 / Real.log threshold ≤
      (m : ℝ) * logTwoUpper / logThresholdLower := by
  have hnum : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * logTwoUpper := by
    gcongr
    exact log_two_lt_logTwoUpper.le
  exact div_le_div₀
    (mul_nonneg (Nat.cast_nonneg m) (by norm_num [logTwoUpper])) hnum
    logThresholdLower_pos logThresholdLower_le_log_threshold

theorem dyadicLowerTerm_pos_of_le_seventeen {m : ℕ} (hm : m ≤ 17) :
    0 < 1 - (m : ℝ) * logTwoUpper / logThresholdLower := by
  have hm' : (m : ℝ) ≤ 17 := by exact_mod_cast hm
  have hnum : (m : ℝ) * logTwoUpper < logThresholdLower := by
    have hu : logTwoUpper < 1 := by norm_num [logTwoUpper]
    have hlu : 17 * logTwoUpper < 17 * logTwoLower + 1 / 3 := by
      norm_num [logTwoUpper, logTwoLower]
    change (m : ℝ) * logTwoUpper < 17 * logTwoLower + 1 / 3
    calc
      (m : ℝ) * logTwoUpper ≤ 17 * logTwoUpper := by
        gcongr
        norm_num [logTwoUpper]
      _ < 17 * logTwoLower + 1 / 3 := hlu
  have hdiv : (m : ℝ) * logTwoUpper / logThresholdLower < 1 :=
    (div_lt_one logThresholdLower_pos).mpr hnum
  linarith

/-- Certified termwise comparison for every exponent in the exact range. -/
theorem dyadicLowerTerm_le_bdf_term {m : ℕ} (hm : m ≤ 17) :
    dyadicLowerTerm m ≤ bdfPrimePowerTerm threshold 2 (2 ^ m) := by
  have hfactor : 2 * logTwoLower / dyadicSqrtUpper m ≤
      2 * Real.log 2 / Real.sqrt ((2 : ℝ) ^ m) := by
    apply div_le_div₀ (by positivity) (by
      gcongr
      exact logTwoLower_lt_log_two.le)
      (Real.sqrt_pos.2 (by positivity)) (sqrt_two_pow_le_dyadicSqrtUpper m)
  have hfactor_nonneg : 0 ≤ 2 * Real.log 2 / Real.sqrt ((2 : ℝ) ^ m) := by
    have hl : 0 ≤ Real.log 2 := logTwoLower_pos.le.trans logTwoLower_lt_log_two.le
    positivity
  have hcoeff : 1 - (m : ℝ) * logTwoUpper / logThresholdLower ≤
      1 - (m : ℝ) * Real.log 2 / Real.log threshold := by
    exact sub_le_sub_left (two_pow_log_ratio_le m) 1
  have hprod := mul_le_mul hfactor hcoeff
    (dyadicLowerTerm_pos_of_le_seventeen hm).le hfactor_nonneg
  simpa only [bdfPrimePowerTerm, dyadicLowerTerm, threshold, Nat.cast_ofNat,
    Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hprod

/-- Kernel-checkable rational arithmetic: the sum of the certified minorants
for the seventeen genuine dyadic terms exceeds `13/5`. -/
theorem dyadicCertifiedSum_gt : (13 / 5 : ℝ) < dyadicCertifiedSum := by
  norm_num [dyadicCertifiedSum, dyadicExponents, dyadicLowerTerm,
    dyadicSqrtUpper, logThresholdLower, logTwoLower, logTwoUpper]

/-- The main exact finite K28 BDF subcertificate: all seventeen prime-power
terms of the accepted genuine norm-two maximal-order prime, evaluated as real
numbers at `T = 200440`, have sum strictly greater than `13/5`. -/
theorem k28_dyadic_bdf_primePowerSum_gt : (13 / 5 : ℝ) < dyadicPrimePowerSum := by
  apply dyadicCertifiedSum_gt.trans_le
  unfold dyadicCertifiedSum dyadicPrimePowerSum
  rw [dyadicNorm_eq_two]
  simp only [dyadicExponents, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  have h1 := dyadicLowerTerm_le_bdf_term (m := 1) (by norm_num)
  have h2 := dyadicLowerTerm_le_bdf_term (m := 2) (by norm_num)
  have h3 := dyadicLowerTerm_le_bdf_term (m := 3) (by norm_num)
  have h4 := dyadicLowerTerm_le_bdf_term (m := 4) (by norm_num)
  have h5 := dyadicLowerTerm_le_bdf_term (m := 5) (by norm_num)
  have h6 := dyadicLowerTerm_le_bdf_term (m := 6) (by norm_num)
  have h7 := dyadicLowerTerm_le_bdf_term (m := 7) (by norm_num)
  have h8 := dyadicLowerTerm_le_bdf_term (m := 8) (by norm_num)
  have h9 := dyadicLowerTerm_le_bdf_term (m := 9) (by norm_num)
  have h10 := dyadicLowerTerm_le_bdf_term (m := 10) (by norm_num)
  have h11 := dyadicLowerTerm_le_bdf_term (m := 11) (by norm_num)
  have h12 := dyadicLowerTerm_le_bdf_term (m := 12) (by norm_num)
  have h13 := dyadicLowerTerm_le_bdf_term (m := 13) (by norm_num)
  have h14 := dyadicLowerTerm_le_bdf_term (m := 14) (by norm_num)
  have h15 := dyadicLowerTerm_le_bdf_term (m := 15) (by norm_num)
  have h16 := dyadicLowerTerm_le_bdf_term (m := 16) (by norm_num)
  have h17 := dyadicLowerTerm_le_bdf_term (m := 17) (by norm_num)
  linarith

end
end Elkies28.K28BDFDyadicCertificate
