import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Conditional boundary values on the unit circle

Dirichlet's test plus Abel's limit theorem. The partial-sum formulation is
intentional: at a boundary point the series need not be unconditionally summable.
-/

noncomputable section

open Filter Finset Complex
open scoped Topology

namespace New.OddPart

/-- Dirichlet's test for the logarithmic power series at a non-one point of the
unit circle. -/
lemma exists_limit_pow_succ_div_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ∃ l : ℂ, Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, z ^ (i + 1) / (i + 1)) atTop (𝓝 l) := by
  have hz1norm : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hgb (n : ℕ) : ‖∑ i ∈ range n, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
    have hpow : (∑ i ∈ range n, z ^ (i + 1)) = z * ∑ i ∈ range n, z ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by rw [pow_succ, mul_comm])
    rw [hpow, norm_mul, hz, one_mul, geom_sum_eq hz1, norm_div]
    have hnum : ‖z ^ n - 1‖ ≤ 2 := by
      calc
        ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
    exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
  have hanti : Antitone (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
    intro m n hmn
    have hmn' : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    simpa [one_div] using one_div_le_one_div_of_le (show (0 : ℝ) < (m + 1 : ℕ) by positivity) hmn'
  have hzero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero hgb
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨l, ?_⟩
  convert hl using 1
  ext n
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- Abel's limit theorem evaluates that conditional limit by the logarithm,
provided the endpoint is on the logarithm's slit plane. -/
lemma limit_pow_succ_div_eq_neg_log_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1)
    (hslit : 1 - z ∈ slitPlane) :
    ∃ l : ℂ, Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, z ^ (i + 1) / (i + 1)) atTop (𝓝 l) ∧
      l = -log (1 - z) := by
  obtain ⟨l, hl⟩ := exists_limit_pow_succ_div_of_norm_eq_one hz hz1
  refine ⟨l, hl, ?_⟩
  let f : ℕ → ℂ := fun n ↦ if n = 0 then 0 else z ^ n / n
  have hfl : Tendsto (fun n : ℕ ↦ ∑ i ∈ range n, f i) atTop (𝓝 l) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    convert hl using 1
    ext n
    rw [sum_range_succ']
    simp [f]
  have hAbel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hfl
  rw [tendsto_map'_iff] at hAbel
  have hpath : Tendsto (fun r : ℝ ↦ 1 - (r : ℂ) * z) (𝓝[<] 1) (𝓝 (1 - z)) := by
    have h : ContinuousAt (fun r : ℝ ↦ 1 - (r : ℂ) * z) 1 := by fun_prop
    simpa using (h.tendsto.mono_left nhdsWithin_le_nhds)
  have hlog : Tendsto (fun r : ℝ ↦ -log (1 - (r : ℂ) * z)) (𝓝[<] 1)
      (𝓝 (-log (1 - z))) := (hpath.clog hslit).neg
  apply tendsto_nhds_unique hAbel
  apply hlog.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr hr0
  have hrnorm : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr
  have hs := Complex.hasSum_taylorSeries_neg_log hrnorm
  rw [← hs.tsum_eq]
  congr 1
  funext n
  by_cases hn : n = 0
  · subst n
    simp [f]
  · simp only [f, hn, ↓reduceIte, mul_pow]
    ring

#print axioms New.OddPart.exists_limit_pow_succ_div_of_norm_eq_one
#print axioms New.OddPart.limit_pow_succ_div_eq_neg_log_of_norm_eq_one

end New.OddPart
