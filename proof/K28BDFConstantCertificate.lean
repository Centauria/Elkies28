import K28MaximalClosure
import TotalRealK28
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Exact constants for the finite K28 BDF threshold certificate

This file proves the non-prime-sum numerical bounds needed at `T = 200440`.
It deliberately does not assert the missing 18,300-term prime-power bound or
any class-group generation statement.  Catalan's constant is defined by its
standard alternating series and bounded by a seven-term partial sum.
-/

open scoped NumberField Topology

namespace Elkies28.K28BDFConstantCertificate

noncomputable section

/-- The positive sequence whose alternating sum is Catalan's constant. -/
def catalanTerm (n : ℕ) : ℝ := 1 / ((2 * (n : ℝ) + 1) ^ 2)

/-- Catalan's constant `G = ∑ n, (-1)^n / (2*n+1)^2`. -/
def catalanConstant : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ n * catalanTerm n

lemma catalanTerm_antitone : Antitone catalanTerm := by
  intro a b hab
  unfold catalanTerm
  have ha : (0 : ℝ) ≤ 2 * (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) ≤ 2 * (b : ℝ) + 1 := by positivity
  have hab' : 2 * (a : ℝ) + 1 ≤ 2 * (b : ℝ) + 1 := by
    have hab'' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have hpos : 0 < (2 * (a : ℝ) + 1) ^ 2 := by positivity
  apply one_div_le_one_div_of_le hpos
  nlinarith

lemma catalanTerm_nonneg (n : ℕ) : 0 ≤ catalanTerm n := by
  unfold catalanTerm
  positivity

lemma catalanTerm_le (n : ℕ) : catalanTerm n ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  unfold catalanTerm
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
    have h : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by
      have hn' : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith
    nlinarith
  exact one_div_le_one_div_of_le (sq_pos_of_pos hn) hle

lemma summable_catalanTerm : Summable catalanTerm := by
  have hs : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) ^ 2 : ℝ)) := by
    have h0 : Summable (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2 : ℝ)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h := (summable_nat_add_iff (f := fun n : ℕ ↦ (1 / (n : ℝ) ^ 2 : ℝ)) 1).mpr h0
    simpa [Nat.cast_add, Nat.cast_one] using h
  exact hs.of_nonneg_of_le catalanTerm_nonneg catalanTerm_le

/-- Seven terms already bound Catalan's constant above by `23/25`. -/
theorem catalanConstant_lt_twentyThree_twentyFifths :
    catalanConstant < 23 / 25 := by
  have hs := summable_catalanTerm
  have hlim := hs.tendsto_alternating_series_tsum
  have hupper := catalanTerm_antitone.tendsto_le_alternating_series hlim 3
  change catalanConstant ≤ _ at hupper
  norm_num [catalanTerm, Finset.sum_range_succ] at hupper
  norm_num at hupper ⊢
  linarith

/-- The discriminant/gamma part of BDF's criterion for a number field. -/
def bdfDiscriminantConstant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(NumberField.discr K : ℤ)| -
    (Module.finrank ℚ K : ℝ) *
      (Real.eulerMascheroniConstant + Real.log (8 * Real.pi)) -
    (NumberField.InfinitePlace.nrRealPlaces K : ℝ) * Real.pi / 2

/-- The negative real-place contribution to `S(T)` for the totally real cubic. -/
def bdfRealPlaceCorrection (T : ℕ) : ℝ :=
  (3 * Real.pi ^ 2 / 2 + 12 * catalanConstant) / Real.log T

lemma log_seventeen_lt : Real.log 17 < 4 * Real.log 2 + 1 / 16 := by
  have hmono : Real.log 17 ≤ Real.log ((17 / 16 : ℝ) * 2 ^ 4) := by
    apply Real.log_le_log (by norm_num)
    norm_num
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hmono
  have hratio : Real.log (17 / 16 : ℝ) < 1 / 16 := by
    have h := Real.log_lt_sub_one_of_pos (x := (17 / 16 : ℝ)) (by norm_num) (by norm_num)
    convert h using 1 <;> norm_num
  norm_num at hmono
  linarith

lemma log_fiftyOne_upper :
    Real.log 51 < 983425253 / 250000000 := by
  have h51 : Real.log 51 = Real.log 3 + Real.log 17 := by
    rw [show (51 : ℝ) = 3 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [h51]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h17 := log_seventeen_lt
  norm_num at h2 h3 ⊢
  linarith

lemma harmonic_fifty_lower : (4499 / 1000 : ℝ) < (harmonic 50 : ℝ) := by
  norm_num [harmonic, Finset.sum_range_succ]

lemma eulerConstant_lower :
    141324747 / 250000000 < Real.eulerMascheroniConstant := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 50
  have hH := harmonic_fifty_lower
  have hlog := log_fiftyOne_upper
  norm_num [Real.eulerMascheroniSeq] at hseq
  norm_num at hH hlog ⊢
  linarith

lemma log_pi_lower :
    Real.log 3 + 7 / 157 < Real.log Real.pi := by
  have hpi : (157 / 50 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6
    norm_num at h ⊢
    linarith
  have hmono : Real.log (157 / 50 : ℝ) < Real.log Real.pi := by
    exact Real.log_lt_log (by norm_num) hpi
  have hratio : 7 / 157 ≤ Real.log (157 / 150 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (157 / 150 : ℝ)) (by norm_num)
    convert h using 1 <;> norm_num
  have heval : Real.log (157 / 50 : ℝ) = Real.log 3 + Real.log (157 / 150 : ℝ) := by
    rw [show (157 / 50 : ℝ) = 3 * (157 / 150 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  rw [heval] at hmono
  linarith

lemma log_eight_pi_lower :
    2529772256079 / 785000000000 < Real.log (8 * Real.pi) := by
  have hpi := log_pi_lower
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_gt_d9
  have heval : Real.log (8 * Real.pi) = 3 * Real.log 2 + Real.log Real.pi := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_mul (by positivity) Real.pi_ne_zero, Real.log_pow]
    ring
  rw [heval]
  norm_num at h2 h3 hpi ⊢
  linarith

set_option maxRecDepth 10000 in
lemma log_K28_discriminant_upper :
    Real.log (K28Cubic.Dfield : ℝ) < 395725724441 / 1250000000 := by
  have hmono : Real.log (K28Cubic.Dfield : ℝ) ≤
      Real.log ((11 / 10 : ℝ) * 3 * 2 ^ 455) := by
    apply Real.log_le_log (by norm_num [K28Cubic.Dfield])
    norm_num [K28Cubic.Dfield, pow_succ]
  rw [Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hmono
  have hratio : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
    have h := Real.log_le_sub_one_of_pos (x := (11 / 10 : ℝ)) (by norm_num)
    convert h using 1 <;> norm_num
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  norm_num at h2 h3 hmono ⊢
  linarith

/-- The exact discriminant/gamma constant is below `300.51`. -/
theorem k28_bdfDiscriminantConstant_lt :
    bdfDiscriminantConstant K28Cubic.K < 30051 / 100 := by
  have hlog := log_K28_discriminant_upper
  have hγ := eulerConstant_lower
  have h8π := log_eight_pi_lower
  have hπ := Real.pi_gt_d6
  rw [bdfDiscriminantConstant, K28Cubic.finrank_K,
    K28TotallyReal.nrRealPlaces_eq_three,
    ← Elkies28.K28MaximalOrder.Dfield_eq_numberField_discr]
  norm_num [K28Cubic.Dfield] at hlog ⊢
  norm_num at hγ h8π hπ ⊢
  linarith

lemma log_threshold_lower :
    1220826522611 / 100000000000 < Real.log 200440 := by
  have hmono : Real.log 200000 ≤ Real.log 200440 := by
    apply Real.log_le_log (by norm_num)
    norm_num
  have hratio : 11 / 5011 ≤ Real.log (200440 / 200000 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (200440 / 200000 : ℝ)) (by norm_num)
    convert h using 1 <;> norm_num
  have heval : Real.log 200440 = 6 * Real.log 2 + 5 * Real.log 5 +
      Real.log (200440 / 200000 : ℝ) := by
    have hmul : Real.log 200000 = 6 * Real.log 2 + 5 * Real.log 5 := by
      rw [show (200000 : ℝ) = 2 ^ 6 * 5 ^ 5 by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    rw [Real.log_div (by norm_num) (by norm_num), hmul]
    ring
  rw [heval]
  have h2 := Real.log_two_gt_d9
  have h5 := Real.log_five_gt_d9
  norm_num at h2 h5 hratio ⊢
  linarith

/-- The real-place correction is below `2.12`. -/
theorem k28_bdfRealPlaceCorrection_lt :
    bdfRealPlaceCorrection 200440 < 53 / 25 := by
  have hG := catalanConstant_lt_twentyThree_twentyFifths
  have hπpos := Real.pi_pos
  have hπ := Real.pi_lt_d6
  have hlog := log_threshold_lower
  have hlogpos : 0 < Real.log 200440 := by
    have h : (0 : ℝ) < 1220826522611 / 100000000000 := by norm_num
    linarith
  have hnum : 3 * Real.pi ^ 2 / 2 + 12 * catalanConstant < 517 / 20 := by
    have hpi2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
    norm_num at hG hpi2 ⊢
    linarith
  rw [bdfRealPlaceCorrection]
  apply (div_lt_iff₀ hlogpos).mpr
  norm_num at hlog hnum ⊢
  linarith

/-- Combined upper bound for the two non-prime-sum quantities in BDF's
threshold comparison. -/
theorem k28_bdf_nonPrimeConstants_lt :
    bdfDiscriminantConstant K28Cubic.K + bdfRealPlaceCorrection 200440 <
      30263 / 100 := by
  have hD := k28_bdfDiscriminantConstant_lt
  have hA := k28_bdfRealPlaceCorrection_lt
  norm_num at hD hA ⊢
  linarith

#print axioms catalanConstant_lt_twentyThree_twentyFifths
#print axioms log_K28_discriminant_upper
#print axioms eulerConstant_lower
#print axioms log_threshold_lower
#print axioms k28_bdfDiscriminantConstant_lt
#print axioms k28_bdfRealPlaceCorrection_lt
#print axioms k28_bdf_nonPrimeConstants_lt

end
end Elkies28.K28BDFConstantCertificate
