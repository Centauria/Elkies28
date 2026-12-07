import K28MaximalClosure
import TotalRealK28
import New.Reduction.Zeros.PrimeError
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The unconditional BDF criterion does not apply to K28 at small cutoffs

BDF Corollary 5.2 uses the prime weight `4 / (1 + n)`, not the RH weight
`2 / sqrt n`. We record that literal sum and its archimedean constants, and
prove an upper bound using only `vonMangoldtK_le_finrank_mul_vonMangoldt` and
`sum_vonMangoldt_div_le`. Consequently its hypothesis is false for K28 at every
cutoff `1 < T ≤ 2^34`, in particular at `200440`. This is not a generation theorem.
-/

open scoped NumberField BigOperators
open ArithmeticFunction Finset

namespace Elkies28.K28BDFUnconditionalObstruction

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Grouped prime-power part in BDF equation (24), including its factor 4. -/
@[irreducible] def bdfUncondPrimeSum (K : Type) [Field K] [NumberField K] (T : ℕ) : ℝ :=
  4 * ∑ n ∈ Finset.range T,
    New.vonMangoldtK K n * (1 - Real.log n / Real.log T) / (1 + n)

/-- Positive term subtracted in BDF equation (24), with `h₁ = π²/4`, `h₂ = log 4`. -/
@[irreducible] def bdfUncondArchCorrection (K : Type) [Field K] [NumberField K] (T : ℕ) : ℝ :=
  ((Module.finrank ℚ K : ℝ) * Real.pi ^ 2 / 4 +
    (NumberField.InfinitePlace.nrRealPlaces K : ℝ) * Real.log 4) / Real.log T

/-- Exact left side `S_uncond(T)` of the Corollary 5.2 comparison. -/
@[irreducible] def bdfUncondS (K : Type) [Field K] [NumberField K] (T : ℕ) : ℝ :=
  bdfUncondPrimeSum K T - bdfUncondArchCorrection K T

/-- Exact right side after moving the `1/log T` terms to the left. -/
@[irreducible] def bdfUncondD (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(NumberField.discr K : ℤ)| -
    (Module.finrank ℚ K : ℝ) *
      (Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) -
    (NumberField.InfinitePlace.nrRealPlaces K : ℝ)

/-- Sums over `0, ..., N` and `1, ..., N` agree when the term at zero vanishes. -/
lemma sum_range_succ_eq_sum_Ioc {f : ℕ → ℝ} (hf : f 0 = 0) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), f n) = ∑ n ∈ Finset.Ioc 0 N, f n := by
  induction N with
  | zero => simp [hf, Finset.Ioc_self]
  | succ N ih =>
      simp only [Finset.sum_range_succ, ih,
        Finset.sum_Ioc_succ_top (Nat.zero_le N)]

/-- Finite-range form of the elementary Mertens bound retained in CFT. -/
lemma sum_range_vonMangoldt_div_le_of_pos {T : ℕ} (hT : 0 < T) :
    (∑ n ∈ Finset.range T, vonMangoldt n / (n : ℝ)) ≤ Real.log T + 1 := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  rw [sum_range_succ_eq_sum_Ioc (f := fun n : ℕ ↦ vonMangoldt n / (n : ℝ)) (by simp) N]
  rw [Nat.cast_succ]
  calc
    (∑ n ∈ Finset.Ioc 0 N, vonMangoldt n / (n : ℝ))
        ≤ ∑ n ∈ Finset.Ioc 0 (N + 1), vonMangoldt n / (n : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ioc_subset_Ioc_right (Nat.le_succ N))
          intro n _ _
          exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
    _ ≤ Real.log (N + 1) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using New.sum_vonMangoldt_div_le (N + 1)

/-- Compare one unconditional BDF summand with the rational Mertens summand. -/
lemma bdfUncondTerm_le (K : Type) [Field K] [NumberField K]
    {T : ℕ} (hT : 1 < T) {n : ℕ} (hn : n ∈ Finset.range T) :
    New.vonMangoldtK K n * (1 - Real.log n / Real.log T) / (1 + n) ≤
      ((Module.finrank ℚ K : ℝ) * vonMangoldt n) / (n : ℝ) := by
  by_cases hn0 : n = 0
  · subst n
    simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hnT : n < T := Finset.mem_range.mp hn
  have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  have hlogn : 0 ≤ Real.log n / Real.log T :=
    div_nonneg (Real.log_natCast_nonneg n) hlogT.le
  have htent : 1 - Real.log n / Real.log T ≤ 1 := by linarith
  have hK : 0 ≤ New.vonMangoldtK K n := New.vonMangoldtK_nonneg K n
  calc
    New.vonMangoldtK K n * (1 - Real.log n / Real.log T) / (1 + n)
        ≤ New.vonMangoldtK K n / (1 + n) := by
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hK htent) (by positivity)
    _ ≤ New.vonMangoldtK K n / (n : ℝ) := by
          apply div_le_div_of_nonneg_left hK (by exact_mod_cast hnpos)
          exact_mod_cast Nat.le_add_left n 1
    _ ≤ ((Module.finrank ℚ K : ℝ) * vonMangoldt n) / (n : ℝ) := by
          exact div_le_div_of_nonneg_right
            (New.vonMangoldtK_le_finrank_mul_vonMangoldt K n) (by positivity)

/-- Cutoff-wide upper bound for the complete prime-ideal sum, with no splitting
computation or zero-free-region hypothesis. -/
theorem bdfUncondPrimeSum_le (K : Type) [Field K] [NumberField K]
    {T : ℕ} (hT : 1 < T) :
    bdfUncondPrimeSum K T ≤
      (4 * (Module.finrank ℚ K : ℝ)) * (Real.log T + 1) := by
  unfold bdfUncondPrimeSum
  calc
    (4 * ∑ n ∈ Finset.range T,
        New.vonMangoldtK K n * (1 - Real.log n / Real.log T) / (1 + n))
        ≤ 4 * ∑ n ∈ Finset.range T,
          ((Module.finrank ℚ K : ℝ) * vonMangoldt n) / (n : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
            exact Finset.sum_le_sum fun n hn ↦ bdfUncondTerm_le K hT hn
    _ = (4 * (Module.finrank ℚ K : ℝ)) *
          ∑ n ∈ Finset.range T, vonMangoldt n / (n : ℝ) := by
            simp_rw [mul_div_assoc, ← Finset.mul_sum]
            ring
    _ ≤ (4 * (Module.finrank ℚ K : ℝ)) * (Real.log T + 1) := by
            gcongr
            exact sum_range_vonMangoldt_div_le_of_pos (by omega)

/-- The subtracted archimedean term is nonnegative for `T > 1`. -/
lemma bdfUncondArchCorrection_nonneg (K : Type) [Field K] [NumberField K]
    {T : ℕ} (hT : 1 < T) : 0 ≤ bdfUncondArchCorrection K T := by
  unfold bdfUncondArchCorrection
  have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  apply div_nonneg _ hlogT.le
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  positivity

/-- The complete Corollary 5.2 left side has the same elementary upper bound. -/
theorem bdfUncondS_le (K : Type) [Field K] [NumberField K]
    {T : ℕ} (hT : 1 < T) :
    bdfUncondS K T ≤ (4 * (Module.finrank ℚ K : ℝ)) * (Real.log T + 1) := by
  have hp := bdfUncondPrimeSum_le K hT
  have ha := bdfUncondArchCorrection_nonneg K hT
  unfold bdfUncondS
  linarith

set_option maxRecDepth 10000 in
/-- A deliberately loose lower bound for the exact K28 discriminant/gamma constant. -/
theorem three_hundred_lt_k28_bdfUncondD : 300 < bdfUncondD K28Cubic.K := by
  have hmono : Real.log ((2 : ℝ) ^ 456) ≤ Real.log (K28Cubic.Dfield : ℝ) := by
    apply Real.log_le_log (by positivity)
    norm_num [K28Cubic.Dfield, pow_succ]
  rw [Real.log_pow] at hmono
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ := Real.pi_lt_d6
  have h4π : Real.log (4 * Real.pi) ≤ Real.log 16 := by
    apply Real.log_le_log (by positivity)
    norm_num at hπ ⊢
    linarith
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [h16] at h4π
  rw [bdfUncondD, K28Cubic.finrank_K,
    K28TotallyReal.nrRealPlaces_eq_three,
    ← Elkies28.K28MaximalOrder.Dfield_eq_numberField_discr]
  norm_num [K28Cubic.Dfield] at hmono ⊢
  norm_num at h2lo h2hi hγ hπ h4π ⊢
  linarith

/-- For every cutoff through `2^34`, the exact BDF Corollary 5.2 inequality is
false for K28. This is not an assertion that generation itself is false. -/
theorem k28_bdfUncond_criterion_fails {T : ℕ} (hT : 1 < T)
    (hTbound : T ≤ 2 ^ 34) : bdfUncondS K28Cubic.K T < bdfUncondD K28Cubic.K := by
  have hS := bdfUncondS_le K28Cubic.K hT
  rw [K28Cubic.finrank_K] at hS
  have hlog : Real.log T ≤ 34 * Real.log 2 := by
    have hm : Real.log T ≤ Real.log ((2 : ℝ) ^ 34) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hTbound
    rw [Real.log_pow] at hm
    norm_num at hm ⊢
    exact hm
  have h2 := Real.log_two_lt_d9
  have hD := three_hundred_lt_k28_bdfUncondD
  norm_num at hS h2 ⊢
  linarith

-- The literal `200440` instance is stated in the separate audit module.
#print sig bdfUncondPrimeSum_le
#print sig bdfUncondS_le
#print sig three_hundred_lt_k28_bdfUncondD
#print sig k28_bdfUncond_criterion_fails

#print axioms sum_range_vonMangoldt_div_le_of_pos
#print axioms bdfUncondTerm_le
#print axioms bdfUncondPrimeSum_le
#print axioms bdfUncondS_le
#print axioms three_hundred_lt_k28_bdfUncondD
#print axioms k28_bdfUncond_criterion_fails

end
end Elkies28.K28BDFUnconditionalObstruction
