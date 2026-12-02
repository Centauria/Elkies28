import ClassicalSawtooth
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd

/-!
# Abel continuity for Dirichlet series with bounded coefficient partial sums

The natural partial sums are used at the boundary; no unconditional summability
is asserted for the original conditionally convergent series.
-/

noncomputable section

namespace New.OddPart

open Filter Finset Complex Real
open scoped Topology

/-- Partial sums of the coefficients. -/
def coeffPartial {E : Type*} [AddCommGroup E] (v : ℕ → E) (n : ℕ) : E :=
  ∑ i ∈ range n, v i

/-- The weight `(i+1)^(-σ)` on positive integers. -/
def dirichletWeight (σ : ℝ) (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ) ^ (-σ)

/-- The absolutely controlled series obtained by Abel summation by parts. -/
def dirichletAbelTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) (σ : ℝ) (i : ℕ) : E :=
  (dirichletWeight σ i - dirichletWeight σ (i + 1)) • coeffPartial v (i + 1)

lemma dirichletWeight_pos (σ : ℝ) (i : ℕ) : 0 < dirichletWeight σ i := by
  unfold dirichletWeight
  positivity

lemma dirichletWeight_succ_le {σ : ℝ} (hσ : 0 ≤ σ) (i : ℕ) :
    dirichletWeight σ (i + 1) ≤ dirichletWeight σ i := by
  unfold dirichletWeight
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by norm_cast; omega) (by linarith)

/-- The exponent interval `[1,2]` gives a uniform second-power majorant for the
variation of the weights, with no factor growing with the length of a sum. -/
lemma dirichletWeight_sub_norm_le {σ : ℝ} (hσ : σ ∈ Set.Icc 1 2) (i : ℕ) :
    ‖dirichletWeight σ i - dirichletWeight σ (i + 1)‖ ≤
      2 * ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  let n : ℝ := (i + 1 : ℕ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hderiv : ∀ x ∈ Set.Icc n (n + 1),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ (-σ)) ((-σ) * x ^ (-σ - 1)) (Set.Icc n (n + 1)) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (hn.trans_le hx.1)
    convert (Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hx0)).hasDerivWithinAt using 1 <;> ring
  have hbound : ∀ x ∈ Set.Ico n (n + 1), ‖(-σ) * x ^ (-σ - 1)‖ ≤ 2 * n ^ (-2 : ℝ) := by
    intro x hx
    have hx1 : 1 ≤ x := by
      have hn1 : 1 ≤ n := by dsimp [n]; norm_cast; omega
      exact hn1.trans hx.1
    have hxpow1 : x ^ (-σ - 1) ≤ x ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hσ.1])
    have hxpow2 : x ^ (-2 : ℝ) ≤ n ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hn hx.1 (by norm_num)
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by linarith [hσ.1] : 0 ≤ σ),
      Real.norm_of_nonneg (Real.rpow_nonneg (hn.le.trans hx.1) (-σ - 1))]
    calc
      σ * x ^ (-σ - 1) ≤ 2 * x ^ (-σ - 1) :=
        mul_le_mul_of_nonneg_right hσ.2 (Real.rpow_nonneg (hn.le.trans hx.1) _)
      _ ≤ 2 * x ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hxpow1 (by norm_num)
      _ ≤ 2 * n ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hxpow2 (by norm_num)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (n + 1) (by simp)
  have hdiff : ‖n ^ (-σ) - (n + 1) ^ (-σ)‖ ≤ 2 * n ^ (-2 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_sub_comm, add_sub_cancel_left, mul_one] using hm
  simpa only [dirichletWeight, n, Nat.cast_add, Nat.cast_one] using hdiff

lemma dirichletAbelTerm_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℕ → E} {B σ : ℝ} (hσ : σ ∈ Set.Icc 1 2)
    (hB : ∀ n, ‖coeffPartial v n‖ ≤ B) (i : ℕ) :
    ‖dirichletAbelTerm v σ i‖ ≤ (2 * B) * ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hw := dirichletWeight_sub_norm_le (i := i) hσ
  rw [dirichletAbelTerm, norm_smul]
  calc
    ‖dirichletWeight σ i - dirichletWeight σ (i + 1)‖ * ‖coeffPartial v (i + 1)‖
        ≤ ‖dirichletWeight σ i - dirichletWeight σ (i + 1)‖ * B :=
      mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    _ ≤ (2 * ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) * B :=
      mul_le_mul_of_nonneg_right hw hB0
    _ = (2 * B) * ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by ring

/-- A summable uniform majorant on `1 ≤ σ ≤ 2`. -/
lemma summable_dirichletAbel_bound {B : ℝ} :
    Summable (fun i : ℕ ↦ (2 * B) * ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
  have hs : Summable (fun i : ℕ ↦ ((i : ℝ) ^ (-2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hs' : Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun i : ℕ ↦ (i : ℝ) ^ (-2 : ℝ)) 1).mpr hs
  exact hs'.mul_left _

lemma summable_dirichletAbelTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} {B σ : ℝ} (hσ : σ ∈ Set.Icc 1 2)
    (hB : ∀ n, ‖coeffPartial v n‖ ≤ B) : Summable (dirichletAbelTerm v σ) :=
  (summable_dirichletAbel_bound (B := B)).of_norm_bounded (dirichletAbelTerm_norm_le hσ hB)

lemma weighted_partial_sum_by_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) (σ : ℝ) (N : ℕ) :
    (∑ i ∈ range N, dirichletWeight σ i • v i) =
      dirichletWeight σ (N - 1) • coeffPartial v N +
        ∑ i ∈ range (N - 1), dirichletAbelTerm v σ i := by
  rw [Finset.sum_range_by_parts, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dirichletAbelTerm, coeffPartial]
  rw [← neg_smul]
  congr 1
  abel

lemma tendsto_weight_smul_coeffPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℕ → E} {B σ : ℝ} (hσ : 1 ≤ σ) (hB : ∀ n, ‖coeffPartial v n‖ ≤ B) :
    Tendsto (fun N : ℕ ↦ dirichletWeight σ N • coeffPartial v (N + 1)) atTop (𝓝 0) := by
  have hw : Tendsto (dirichletWeight σ) atTop (𝓝 0) := by
    unfold dirichletWeight
    exact (tendsto_rpow_neg_atTop (zero_lt_one.trans_le hσ)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hb : IsBoundedUnder (fun x y : ℝ ↦ x ≤ y) atTop
      (Norm.norm ∘ (fun N : ℕ ↦ coeffPartial v (N + 1))) :=
    ⟨B, eventually_map.mpr (Eventually.of_forall fun N ↦ hB (N + 1))⟩
  have h := NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hw hb
  change Tendsto (fun N : ℕ ↦ dirichletWeight σ N • coeffPartial v (N + 1)) atTop (𝓝 0) at h
  exact h

/-- The original natural partial sums converge to the Abel-by-parts sum at every
exponent in `[1,2]`, including the conditionally convergent endpoint. -/
lemma tendsto_dirichlet_weighted_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} {B σ : ℝ} (hσ : σ ∈ Set.Icc 1 2)
    (hB : ∀ n, ‖coeffPartial v n‖ ≤ B) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ range N, dirichletWeight σ i • v i) atTop
      (𝓝 (∑' i, dirichletAbelTerm v σ i)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hs := (summable_dirichletAbelTerm hσ hB).hasSum.tendsto_sum_nat
  have hb := tendsto_weight_smul_coeffPartial hσ.1 hB
  convert hb.add hs using 1
  · ext N
    rw [weighted_partial_sum_by_parts]
    simp only [Nat.add_sub_cancel]
  · simp

lemma continuous_dirichletWeight (i : ℕ) : Continuous (fun σ ↦ dirichletWeight σ i) := by
  unfold dirichletWeight
  exact (Real.continuous_const_rpow (a := ((i + 1 : ℕ) : ℝ)) (by positivity)).comp continuous_neg

lemma continuous_dirichletAbelTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℕ → E) (i : ℕ) : Continuous (fun σ ↦ dirichletAbelTerm v σ i) := by
  exact ((continuous_dirichletWeight i).sub (continuous_dirichletWeight (i + 1))).smul
    continuous_const

/-- Abel continuity from the right at the conditional endpoint. -/
lemma tendsto_dirichletAbel_tsum_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} {B : ℝ} (hB : ∀ n, ‖coeffPartial v n‖ ≤ B) :
    Tendsto (fun σ : ℝ ↦ ∑' i, dirichletAbelTerm v σ i) (𝓝[>] 1)
      (𝓝 (∑' i, dirichletAbelTerm v 1 i)) := by
  apply tendsto_tsum_of_dominated_convergence (bound := fun i : ℕ ↦
    (2 * B) * ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) summable_dirichletAbel_bound
  · intro i
    exact ((continuous_dirichletAbelTerm v i).continuousAt.continuousWithinAt).tendsto
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds] with σ hσ hσ2
    intro i
    exact dirichletAbelTerm_norm_le ⟨hσ.le, hσ2.le⟩ hB i

/-- Coefficients of the positive-frequency sine series. -/
def sinCoeff (a : ℝ) (i : ℕ) : ℝ := Real.sin (2 * π * a * (i + 1))

lemma coeffPartial_sin_eq_im (a : ℝ) (N : ℕ) :
    coeffPartial (sinCoeff a) N =
      (∑ i ∈ range N, Complex.exp ((2 * π * a : ℝ) * I) ^ (i + 1)).im := by
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hexp : Complex.exp ((2 * π * a : ℝ) * I) ^ (i + 1) =
      Complex.exp (((i + 1 : ℝ) * (2 * π * a) : ℝ) * I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I_im]
  unfold sinCoeff
  congr 1
  push_cast
  ring

lemma coeffPartial_sin_norm_le {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (N : ℕ) :
    ‖coeffPartial (sinCoeff a) N‖ ≤
      2 / ‖Complex.exp ((2 * π * a : ℝ) * I) - 1‖ := by
  let z : ℂ := Complex.exp ((2 * π * a : ℝ) * I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz1 : z ≠ 1 := by
    intro h
    exact (slitPlane_ne_zero (one_sub_exp_two_pi_mul_mem_slitPlane ha)) (sub_eq_zero.mpr h.symm)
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
  rw [Real.norm_eq_abs, coeffPartial_sin_eq_im]
  exact (Complex.abs_im_le_norm _).trans (hgb N)

lemma coeffPartial_complexSin (a : ℝ) (N : ℕ) :
    coeffPartial (fun i ↦ (sinCoeff a i : ℂ)) N = ((coeffPartial (sinCoeff a) N : ℝ) : ℂ) := by
  simp only [coeffPartial, ← Complex.ofReal_sum]

lemma coeffPartial_complexSin_norm_le {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (N : ℕ) :
    ‖coeffPartial (fun i ↦ (sinCoeff a i : ℂ)) N‖ ≤
      2 / ‖Complex.exp ((2 * π * a : ℝ) * I) - 1‖ := by
  rw [coeffPartial_complexSin, Complex.norm_real]
  exact coeffPartial_sin_norm_le ha N

lemma dirichletWeight_smul_complexSin (a σ : ℝ) (i : ℕ) :
    dirichletWeight σ i • (sinCoeff a i : ℂ) =
      (Real.sin (2 * π * a * (i + 1)) : ℂ) / ((i + 1 : ℕ) : ℂ) ^ (σ : ℂ) := by
  rw [Complex.real_smul, dirichletWeight,
    Complex.ofReal_cpow (show 0 ≤ ((i + 1 : ℕ) : ℝ) by positivity)]
  simp only [Complex.ofReal_neg, Complex.ofReal_natCast, Complex.cpow_neg]
  unfold sinCoeff
  rw [div_eq_mul_inv]
  ring

lemma sinZeta_real_eq_dirichletAbel {a σ : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ) =
      ∑' i, dirichletAbelTerm (fun j ↦ (sinCoeff a j : ℂ)) σ i := by
  let v : ℕ → ℂ := fun j ↦ (sinCoeff a j : ℂ)
  have hB : ∀ n, ‖coeffPartial v n‖ ≤ 2 / ‖Complex.exp ((2 * π * a : ℝ) * I) - 1‖ :=
    coeffPartial_complexSin_norm_le ha
  have hs := (HurwitzZeta.hasSum_nat_sinZeta a
    (s := (σ : ℂ)) (by simpa using hσ)).tendsto_sum_nat
  have hs' := (tendsto_add_atTop_iff_nat 1).mpr hs
  have hs'' : Tendsto (fun N : ℕ ↦ ∑ i ∈ range N, dirichletWeight σ i • v i) atTop
      (𝓝 (HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ))) := by
    convert hs' using 1
    ext N
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, Real.sin_zero, Complex.ofReal_zero, zero_div, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [v, Nat.cast_add, Nat.cast_one] using dirichletWeight_smul_complexSin a σ i
  exact tendsto_nhds_unique hs'' (tendsto_dirichlet_weighted_partial ⟨hσ.le, hσ2⟩ hB)

lemma dirichletAbel_one_eq_sawtooth {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    (∑' i, dirichletAbelTerm (fun j ↦ (sinCoeff a j : ℂ)) 1 i) =
      ((π * (1 / 2 - a) : ℝ) : ℂ) := by
  have hB := coeffPartial_complexSin_norm_le ha
  have hsaw := (tendsto_sum_sin_two_pi_div ha).ofReal
  have hsaw' : Tendsto (fun N : ℕ ↦ ∑ i ∈ range N,
      dirichletWeight 1 i • (sinCoeff a i : ℂ)) atTop
      (𝓝 (((π * (1 / 2 - a)) : ℝ) : ℂ)) := by
    convert hsaw using 1
    ext N
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [dirichletWeight_smul_complexSin]
    simp only [Complex.ofReal_one, Complex.cpow_one, Complex.ofReal_div, Complex.ofReal_natCast]
    congr 2
    · push_cast
      ring
    · norm_cast
  exact tendsto_nhds_unique
    (tendsto_dirichlet_weighted_partial (σ := (1 : ℝ)) ⟨le_rfl, by norm_num⟩ hB) hsaw'

/-- The value of the analytically continued sine zeta function at one is the
conditional sawtooth Fourier limit. -/
lemma sinZeta_one_eq_sawtooth {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    HurwitzZeta.sinZeta (a : UnitAddCircle) 1 = ((π * (1 / 2 - a) : ℝ) : ℂ) := by
  have hB := coeffPartial_complexSin_norm_le ha
  have hright : Tendsto (fun σ : ℝ ↦ HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ))
      (𝓝[>] 1) (𝓝 (∑' i, dirichletAbelTerm (fun j ↦ (sinCoeff a j : ℂ)) 1 i)) := by
    apply (tendsto_dirichletAbel_tsum_right hB).congr'
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds] with σ hσ hσ2
    exact (sinZeta_real_eq_dirichletAbel ha hσ hσ2.le).symm
  have hcont : Tendsto (fun σ : ℝ ↦ HurwitzZeta.sinZeta (a : UnitAddCircle) (σ : ℂ))
      (𝓝 1) (𝓝 (HurwitzZeta.sinZeta (a : UnitAddCircle) 1)) := by
    simpa only [Complex.ofReal_one, Function.comp_def] using
      (HurwitzZeta.differentiableAt_sinZeta (a : UnitAddCircle) (1 : ℂ)).continuousAt.tendsto.comp
        (Complex.continuous_ofReal.tendsto (1 : ℝ))
  have hone := tendsto_nhds_unique (hcont.mono_left nhdsWithin_le_nhds) hright
  exact hone.trans (dirichletAbel_one_eq_sawtooth ha)

#print axioms New.OddPart.tendsto_dirichlet_weighted_partial
#print axioms New.OddPart.tendsto_dirichletAbel_tsum_right
#print axioms New.OddPart.dirichletAbel_one_eq_sawtooth
#print axioms New.OddPart.sinZeta_one_eq_sawtooth

end New.OddPart
