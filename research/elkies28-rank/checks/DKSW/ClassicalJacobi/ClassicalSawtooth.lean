import ClassicalAbelBoundary

noncomputable section

namespace New.OddPart

open Filter Finset Complex Real
open scoped Topology

lemma one_sub_exp_two_pi_mul_mem_slitPlane {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    1 - Complex.exp ((2 * π * a : ℝ) * I) ∈ slitPlane := by
  have hcos : Real.cos (2 * π * a) < 1 := by
    apply lt_of_le_of_ne (Real.cos_le_one _)
    intro h
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt
      (x := 2 * π * a) (by nlinarith [ha.1, ha.2, Real.pi_pos])
      (by nlinarith [ha.2, Real.pi_pos])).mp h
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero) ha.1.ne') hz
  rw [Complex.mem_slitPlane_iff]
  left
  simp only [sub_re, one_re, Complex.exp_ofReal_mul_I, add_re, ofReal_re, mul_re, ofReal_im, I_re,
    I_im, mul_zero, zero_mul, sub_zero, zero_add]
  simpa using sub_pos.mpr hcos

lemma arg_one_sub_exp_two_pi_mul {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    (1 - Complex.exp ((2 * π * a : ℝ) * I)).arg = π * a - π / 2 := by
  have hsin : 0 < Real.sin (π * a) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha.1) (by nlinarith [ha.2, Real.pi_pos])
  have hfactor : 1 - Complex.exp ((2 * π * a : ℝ) * I) =
      (2 * Real.sin (π * a) : ℝ) *
        (Real.cos (π * a - π / 2) + Real.sin (π * a - π / 2) * I) := by
    have harg : 2 * π * a = 2 * (π * a) := by ring
    rw [Complex.exp_ofReal_mul_I, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    apply Complex.ext
    · simp only [sub_re, one_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
        mul_zero, zero_mul, sub_zero, zero_add]
      rw [harg, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (π * a)]
    · simp only [sub_im, one_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
        mul_zero, zero_mul, sub_zero, zero_add]
      rw [harg, Real.sin_two_mul]
      ring
  rw [hfactor]
  simpa using (arg_mul_cos_add_sin_mul_I (r := 2 * Real.sin (π * a)) (θ := π * a - π / 2)
    (mul_pos (by norm_num) hsin)
    ⟨by nlinarith [ha.1, Real.pi_pos], by nlinarith [ha.2, Real.pi_pos]⟩)

/-- The conditionally convergent sawtooth Fourier series, obtained as the
imaginary part of the logarithmic boundary value. -/
lemma tendsto_sum_sin_two_pi_div {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ range n,
      Real.sin (2 * π * (i + 1) * a) / (i + 1)) atTop (𝓝 (π * (1 / 2 - a))) := by
  let z : ℂ := Complex.exp ((2 * π * a : ℝ) * I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz1 : z ≠ 1 := by
    intro h
    exact (slitPlane_ne_zero (one_sub_exp_two_pi_mul_mem_slitPlane ha)) (sub_eq_zero.mpr h.symm)
  obtain ⟨l, hl, hlog⟩ := limit_pow_succ_div_eq_neg_log_of_norm_eq_one hz hz1
    (one_sub_exp_two_pi_mul_mem_slitPlane ha)
  have him : l.im = π * (1 / 2 - a) := by
    rw [hlog, neg_im, Complex.log_im, show 1 - z = 1 - Complex.exp ((2 * π * a : ℝ) * I) from rfl,
      arg_one_sub_exp_two_pi_mul ha]
    ring
  have hl_im := (Complex.continuous_im.tendsto l).comp hl
  rw [him] at hl_im
  convert hl_im using 1
  ext n
  simp only [Function.comp_apply, im_sum]
  apply Finset.sum_congr rfl
  intro i _
  change Real.sin (2 * π * (i + 1) * a) / (i + 1) =
    (z ^ (i + 1) / ((i : ℂ) + 1)).im
  rw [show ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) by norm_num]
  have hexp : z ^ (i + 1) = Complex.exp (((i + 1 : ℝ) * (2 * π * a) : ℝ) * I) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp]
  simp only [div_natCast_im, Complex.exp_ofReal_mul_I_im]
  congr 2
  push_cast
  ring
  all_goals norm_cast

#print axioms New.OddPart.one_sub_exp_two_pi_mul_mem_slitPlane
#print axioms New.OddPart.arg_one_sub_exp_two_pi_mul
#print axioms New.OddPart.tendsto_sum_sin_two_pi_div

end New.OddPart
