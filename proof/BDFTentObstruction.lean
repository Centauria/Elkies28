import Mathlib

set_option maxHeartbeats 1000000

/-!
# The tent transform does not become positive in the proved zero strip

For BDF's tent weight `F(x) = 1 - x / L`, equation (4) of
Belabas--Díaz y Diaz--Friedman uses
`2 ∫₀ᴸ F(x) cosh(xz) dx`, where `z = s - 1/2`.
This file evaluates that literal integral by an exact primitive.

At the K28 threshold `L = log 200440`, the transform has negative real part
at `z = 1/3 + Iπ/L`, hence at `s = 5/6 + Iπ/L`.  This point lies strictly
inside the proved localization `1/32 ≤ Re ρ ≤ 31/32` and off the critical
line.  Consequently that localization does not, by itself, make the BDF
pointwise zero weights nonnegative.  No assertion is made that the displayed
point is a zero of an L-function, and no class-group generation statement is
proved or assumed.
-/

open scoped Interval
open MeasureTheory

namespace Elkies28.BDFTentObstruction

noncomputable section

/-- The symmetric BDF transform of the tent weight, with `z = s - 1/2`. -/
def bdfTentPhi (L : ℝ) (z : ℂ) : ℂ :=
  2 * ∫ x : ℝ in (0 : ℝ)..L,
    ((1 : ℂ) - (x : ℂ) / (L : ℂ)) * Complex.cosh ((x : ℂ) * z)

/-- An exact primitive of `(1 - x/L) cosh(xz)`. -/
def tentPrimitive (L : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((1 : ℂ) - (x : ℂ) / (L : ℂ)) * Complex.sinh ((x : ℂ) * z) / z +
    Complex.cosh ((x : ℂ) * z) / ((L : ℂ) * z ^ 2)

lemma hasDerivAt_tentPrimitive {L : ℝ} {z : ℂ} (hL : L ≠ 0) (hz : z ≠ 0)
    (x : ℝ) :
    HasDerivAt (tentPrimitive L z)
      (((1 : ℂ) - (x : ℂ) / (L : ℂ)) * Complex.cosh ((x : ℂ) * z)) x := by
  have hu : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) - (x : ℂ) / (L : ℂ))
      (-(1 : ℂ) / (L : ℂ)) x := by
    convert (hasDerivAt_const x (1 : ℂ)).sub
      ((HasDerivAt.ofReal_comp (hasDerivAt_id x)).div_const (L : ℂ)) using 1
    · funext y
      simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have hsC : HasDerivAt (fun y : ℂ ↦ Complex.sinh (y * z))
      (z * Complex.cosh ((x : ℂ) * z)) (x : ℂ) := by
    convert (Complex.hasDerivAt_sinh ((x : ℂ) * z)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).mul_const z) using 1
    · funext y
      rfl
    · ring
  have hcC : HasDerivAt (fun y : ℂ ↦ Complex.cosh (y * z))
      (z * Complex.sinh ((x : ℂ) * z)) (x : ℂ) := by
    convert (Complex.hasDerivAt_cosh ((x : ℂ) * z)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).mul_const z) using 1
    · funext y
      rfl
    · ring
  have hs : HasDerivAt (fun x : ℝ ↦ Complex.sinh ((x : ℂ) * z))
      (z * Complex.cosh ((x : ℂ) * z)) x := hsC.comp_ofReal
  have hc : HasDerivAt (fun x : ℝ ↦ Complex.cosh ((x : ℂ) * z))
      (z * Complex.sinh ((x : ℂ) * z)) x := hcC.comp_ofReal
  have hprod := hu.mul (hs.div_const z)
  have hsecond := hc.div_const ((L : ℂ) * z ^ 2)
  have hsum := hprod.add hsecond
  change HasDerivAt (tentPrimitive L z) _ x
  convert hsum using 1
  · funext y
    simp [tentPrimitive, mul_div_assoc]
  · field_simp [hL, hz]
    ring

/-- Closed form of the literal BDF tent integral. -/
theorem bdfTentPhi_eq_closed {L : ℝ} {z : ℂ} (hL : L ≠ 0) (hz : z ≠ 0) :
    bdfTentPhi L z = 2 * (Complex.cosh ((L : ℂ) * z) - 1) / ((L : ℂ) * z ^ 2) := by
  let G := tentPrimitive L z
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) L) : DifferentiableAt ℝ G x :=
    (hasDerivAt_tentPrimitive hL hz x).differentiableAt
  have hfun : deriv G = fun x : ℝ ↦
      ((1 : ℂ) - (x : ℂ) / (L : ℂ)) * Complex.cosh ((x : ℂ) * z) := by
    funext x
    exact (hasDerivAt_tentPrimitive hL hz x).deriv
  have hcont : ContinuousOn (fun x : ℝ ↦
      ((1 : ℂ) - (x : ℂ) / (L : ℂ)) * Complex.cosh ((x : ℂ) * z))
      (Set.uIcc (0 : ℝ) L) := by
    fun_prop
  have hint := intervalIntegral.integral_deriv_eq_sub' G hfun hderiv hcont
  unfold bdfTentPhi
  rw [hint]
  dsimp only [G, tentPrimitive]
  simp [hL]
  field_simp [hL, hz]

lemma cosh_add_pi_I (q : ℝ) :
    Complex.cosh ((q : ℂ) + (Real.pi : ℂ) * Complex.I) = -Complex.cosh (q : ℂ) := by
  have hc : Complex.cosh ((Real.pi : ℂ) * Complex.I) = -1 := by
    rw [Complex.cosh_mul_I]
    exact_mod_cast Real.cos_pi
  have hs : Complex.sinh ((Real.pi : ℂ) * Complex.I) = 0 := by
    rw [Complex.sinh_mul_I]
    simp
  rw [Complex.cosh_add, hc, hs]
  ring

/-- On the critical line, the same closed form is the nonnegative Fourier
cosine weight used by BDF, stated here for nonzero frequency. -/
theorem bdfTentPhi_re_criticalLine {L t : ℝ} (hL : 0 < L) (ht : t ≠ 0) :
    (bdfTentPhi L ((t : ℂ) * Complex.I)).re =
      2 * (1 - Real.cos (L * t)) / (L * t ^ 2) := by
  have hz : (t : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hLz : (L : ℂ) * ((t : ℂ) * Complex.I) =
      ((L * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hzsq : ((t : ℂ) * Complex.I) ^ 2 = ((-t ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two]
  have hmain : bdfTentPhi L ((t : ℂ) * Complex.I) =
      ((2 * (1 - Real.cos (L * t)) / (L * t ^ 2) : ℝ) : ℂ) := by
    rw [bdfTentPhi_eq_closed hL.ne' hz, hLz, Complex.cosh_mul_I, hzsq,
      ← Complex.ofReal_cos]
    norm_cast
    field_simp [hL.ne', ht]
    ring
  have hre := congrArg Complex.re hmain
  simpa only [Complex.ofReal_re] using hre

/-- The critical-line weights are nonnegative, in contrast with the explicit
negative off-critical-line value below in the wider proved zero region. -/
theorem bdfTentPhi_re_criticalLine_nonneg {L t : ℝ} (hL : 0 < L) (ht : t ≠ 0) :
    0 ≤ (bdfTentPhi L ((t : ℂ) * Complex.I)).re := by
  rw [bdfTentPhi_re_criticalLine hL ht]
  have hc : 0 ≤ 1 - Real.cos (L * t) := sub_nonneg.mpr (Real.cos_le_one _)
  have hd : 0 < L * t ^ 2 := mul_pos hL (sq_pos_of_ne_zero ht)
  positivity

/-- A negative off-critical-line value of the BDF tent transform whenever
`L*c > π`.
Here the corresponding critical-strip point is `s = 1/2 + c + Iπ/L`. -/
theorem bdfTentPhi_re_neg_of_pi_lt {L c : ℝ} (hL : 0 < L) (hq : Real.pi < L * c) :
    (bdfTentPhi L ((c : ℂ) + (Real.pi / L : ℂ) * Complex.I)).re < 0 := by
  let z : ℂ := (c : ℂ) + (Real.pi / L : ℂ) * Complex.I
  let q : ℝ := L * c
  let A : ℂ := 2 * (-Complex.cosh (q : ℂ) - 1)
  let B : ℂ := (L : ℂ) * z ^ 2
  have hpi : (Real.pi / L : ℂ) ≠ 0 := by
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      (Complex.ofReal_ne_zero.mpr hL.ne')
  have hz : z ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    have : ((Real.pi : ℂ) / (L : ℂ)) = 0 := by simpa [z] using hi
    exact hpi this
  have hLz : (L : ℂ) * z = (q : ℂ) + (Real.pi : ℂ) * Complex.I := by
    dsimp [z, q]
    push_cast
    field_simp [hL.ne']
  have hclosed := bdfTentPhi_eq_closed (z := z) hL.ne' hz
  have hphi : bdfTentPhi L z = A / B := by
    rw [hclosed]
    dsimp [A, B]
    rw [hLz, cosh_add_pi_I]
  have hAre : A.re = -2 * (Real.cosh q + 1) := by
    simp [A, Complex.cosh_ofReal_re]
    ring
  have hAim : A.im = 0 := by
    simp [A, Complex.cosh_ofReal_im]
  have hBre : B.re = L * (c ^ 2 - (Real.pi / L) ^ 2) := by
    simp [B, z, pow_two, Complex.mul_re]
  have hcp : Real.pi / L < c := (div_lt_iff₀ hL).mpr (by simpa [mul_comm] using hq)
  have hcp0 : 0 < Real.pi / L := div_pos Real.pi_pos hL
  have hsq : 0 < c ^ 2 - (Real.pi / L) ^ 2 := by nlinarith
  have hBre0 : 0 < B.re := by rw [hBre]; positivity
  have hBne : B ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    rw [hBre] at hr
    have hr0 : L * (c ^ 2 - (Real.pi / L) ^ 2) = 0 := by simpa using hr
    exact (mul_ne_zero hL.ne' (ne_of_gt hsq)) hr0
  have hnorm : 0 < Complex.normSq B := Complex.normSq_pos.mpr hBne
  rw [show (c : ℂ) + (Real.pi / L : ℂ) * Complex.I = z from rfl, hphi,
    Complex.div_re, hAre, hAim]
  simp only [zero_mul, zero_div, add_zero]
  apply div_neg_of_neg_of_pos _ hnorm
  exact mul_neg_of_neg_of_pos (by
    rw [show (-2 * (Real.cosh q + 1) : ℝ) = -(2 * (Real.cosh q + 1)) by ring]
    exact neg_neg_of_pos (by positivity [Real.cosh_pos q])) hBre0

/-- The literal K28 BDF threshold exceeds `exp 11`; only elementary rational
logarithm bounds are used. -/
lemma eleven_lt_log_200440 : (11 : ℝ) < Real.log 200440 := by
  have hlog2 : (11 / 16 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hmono : Real.log (65536 : ℝ) ≤ Real.log 200440 := by
    apply Real.log_le_log (by norm_num) (by norm_num)
  have hcalc : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
    rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]
    norm_num
  rw [hcalc] at hmono
  linarith

/-- A convenient stronger lower bound at the same threshold. -/
lemma twelve_lt_log_200440 : (12 : ℝ) < Real.log 200440 := by
  have hlog2 : (11 / 16 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hmono : Real.log (196608 : ℝ) ≤ Real.log 200440 := by
    apply Real.log_le_log (by norm_num) (by norm_num)
  have hcalc : Real.log (196608 : ℝ) = 16 * Real.log 2 + Real.log 3 := by
    rw [show (196608 : ℝ) = 3 * 2 ^ 16 by norm_num,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    ring
  rw [hcalc] at hmono
  linarith

/-- An interior, off-critical-line point used in the negative certificate. -/
def k28OffCriticalPoint : ℂ :=
  (5 / 6 : ℂ) + ((Real.pi / Real.log 200440 : ℝ) : ℂ) * Complex.I

lemma k28_log_pos : 0 < Real.log 200440 := by
  linarith [eleven_lt_log_200440]

lemma k28_pi_lt_scaled_log : Real.pi < Real.log 200440 * (1 / 3 : ℝ) := by
  have hstep : (4 : ℝ) ≤ 12 * (1 / 3 : ℝ) := by norm_num
  have hmul := mul_lt_mul_of_pos_right twelve_lt_log_200440
    (show (0 : ℝ) < 1 / 3 by norm_num)
  exact Real.pi_lt_four.trans (hstep.trans_lt hmul)

lemma k28OffCriticalPoint_sub_half : k28OffCriticalPoint - 1 / 2 =
    ((1 / 3 : ℝ) : ℂ) + ((Real.pi / Real.log 200440 : ℝ) : ℂ) * Complex.I := by
  let a : ℂ := ((Real.pi / Real.log 200440 : ℝ) : ℂ)
  change ((5 / 6 : ℂ) + a * Complex.I) - 1 / 2 =
    ((1 / 3 : ℝ) : ℂ) + a * Complex.I
  norm_num
  ring

/-- At the actual K28 cutoff, the literal BDF tent transform is negative at
`k28OffCriticalPoint`.  This is a transform counterexample, not an L-function zero. -/
theorem k28_bdfTentPhi_offCritical_re_neg :
    (bdfTentPhi (Real.log 200440) (k28OffCriticalPoint - 1 / 2)).re < 0 := by
  have h := bdfTentPhi_re_neg_of_pi_lt
    (L := Real.log 200440) (c := (1 / 3 : ℝ))
    k28_log_pos k28_pi_lt_scaled_log
  rw [k28OffCriticalPoint_sub_half]
  simpa only [Complex.ofReal_div] using h

/-- The displayed point lies strictly inside the strip proved by the current
`Re > 31/32` nonvanishing and reflection arguments. -/
theorem k28OffCriticalPoint_re : k28OffCriticalPoint.re = 5 / 6 := by
  simp only [k28OffCriticalPoint, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
  norm_num

/-- Pointwise nonnegativity of the BDF tent weights is false somewhere in the
whole currently proved zero region.  This exhibits a point of the region; it
does not assert that the point is an actual zero. -/
theorem k28_exists_negative_tent_weight_in_proved_zero_region :
    ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ 1 / 32 ≤ s.re ∧ s.re ≤ 31 / 32 ∧
      (bdfTentPhi (Real.log 200440) (s - 1 / 2)).re < 0 := by
  refine ⟨k28OffCriticalPoint, ?_, ?_, ?_, ?_, k28_bdfTentPhi_offCritical_re_neg⟩
  all_goals rw [k28OffCriticalPoint_re] <;> norm_num

end
end Elkies28.BDFTentObstruction

#print sig Elkies28.BDFTentObstruction.bdfTentPhi_eq_closed
#print axioms Elkies28.BDFTentObstruction.bdfTentPhi_eq_closed
#print sig Elkies28.BDFTentObstruction.bdfTentPhi_re_neg_of_pi_lt
#print axioms Elkies28.BDFTentObstruction.bdfTentPhi_re_neg_of_pi_lt
#print sig Elkies28.BDFTentObstruction.k28_bdfTentPhi_offCritical_re_neg
#print axioms Elkies28.BDFTentObstruction.k28_bdfTentPhi_offCritical_re_neg
#print sig Elkies28.BDFTentObstruction.k28OffCriticalPoint_re
#print axioms Elkies28.BDFTentObstruction.k28OffCriticalPoint_re
#print sig Elkies28.BDFTentObstruction.k28_exists_negative_tent_weight_in_proved_zero_region
#print axioms Elkies28.BDFTentObstruction.k28_exists_negative_tent_weight_in_proved_zero_region
#print sig Elkies28.BDFTentObstruction.bdfTentPhi_re_criticalLine
#print axioms Elkies28.BDFTentObstruction.bdfTentPhi_re_criticalLine
#print sig Elkies28.BDFTentObstruction.bdfTentPhi_re_criticalLine_nonneg
#print axioms Elkies28.BDFTentObstruction.bdfTentPhi_re_criticalLine_nonneg
