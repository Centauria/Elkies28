import Mathlib
import K28Audit.AxiomCheck

/-!
# Explicit constants used by Route E

This file contains the elementary real-arithmetic layer of E2.3--E2.5.  The
real digamma function is defined as the derivative of `Real.log ∘ Real.Gamma`;
this is exactly the logarithmic derivative of the real Gamma factor on the
positive real axis.  No analytic input about zeta functions is assumed here.
-/

noncomputable section

open Set Filter

namespace Elkies28.RouteE

/-- The pole term in the logarithmic derivative of `s * (s - 1)`. -/
def P0 (s : ℝ) : ℝ := 1 / s + 1 / (s - 1)

/-- The real digamma function on the positive real axis. -/
def realDigamma (x : ℝ) : ℝ := deriv (Real.log ∘ Real.Gamma) x

/-- The archimedean contribution from `Gamma_R(s)` on positive reals. -/
def g (s : ℝ) : ℝ := realDigamma (s / 2) / 2 - Real.log Real.pi / 2

private lemma differentiableAt_logGamma {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) x := by
  refine (Real.differentiableAt_Gamma ?_).log (Real.Gamma_pos_of_pos hx).ne'
  intro m
  apply ne_of_gt
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private lemma logGamma_add_one {x : ℝ} (hx : 0 < x) :
    (Real.log ∘ Real.Gamma) (x + 1) =
      (Real.log ∘ Real.Gamma) x + Real.log x := by
  simp only [Function.comp_apply]
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  ring

/-- The real digamma recurrence, in the form used by the explicit estimate. -/
theorem realDigamma_add_one {x : ℝ} (hx : 0 < x) :
    realDigamma (x + 1) = realDigamma x + 1 / x := by
  change deriv (Real.log ∘ Real.Gamma) (x + 1) =
    deriv (Real.log ∘ Real.Gamma) x + 1 / x
  rw [← deriv_comp_add_const, one_div, ← Real.deriv_log,
    ← deriv_add (differentiableAt_logGamma hx) (Real.differentiableAt_log hx.ne')]
  apply EventuallyEq.deriv_eq
  filter_upwards [eventually_gt_nhds hx] using fun t ht => logGamma_add_one ht

/-- The elementary upper bound `ψ(x) ≤ log x` for positive real `x`. -/
theorem realDigamma_le_log {x : ℝ} (hx : 0 < x) : realDigamma x ≤ Real.log x := by
  change deriv (Real.log ∘ Real.Gamma) x ≤ Real.log x
  refine (Real.convexOn_log_Gamma.deriv_le_slope (mem_Ioi.mpr hx)
    (mem_Ioi.mpr (by linarith : 0 < x + 1)) (by linarith)
    (differentiableAt_logGamma hx)).trans (le_of_eq ?_)
  rw [slope_def_field, show x + 1 - x = (1 : ℝ) by ring, div_one,
    logGamma_add_one hx, add_sub_cancel_left]

/-- The explicit pole-term estimate at `11/10`. -/
theorem P0_eleven_tenths_lt : P0 (11 / 10) < 11 := by
  norm_num [P0]

/-- The explicit real digamma upper bound at `11/20`. -/
theorem realDigamma_eleven_twentieths_upper :
    realDigamma (11 / 20) ≤ 11 / 20 - 20 / 11 := by
  have hrec := realDigamma_add_one (x := 11 / 20) (by norm_num)
  have hlog := realDigamma_le_log (x := 31 / 20) (by norm_num)
  have hlog_upper := Real.log_lt_sub_one_of_pos
    (x := 31 / 20) (by norm_num) (by norm_num)
  norm_num at hrec
  linarith

/-- `exp 1 < 3 < π` gives the particularly simple bound `1 < log π`. -/
theorem one_lt_log_pi : 1 < Real.log Real.pi := by
  have h := Real.log_lt_log (Real.exp_pos 1)
    (Real.exp_one_lt_three.trans Real.pi_gt_three)
  simpa using h

/-- The archimedean numerical bound needed by E2.3. -/
theorem g_eleven_tenths_lt_neg_one : g (11 / 10) < -1 := by
  have hψ := realDigamma_eleven_twentieths_upper
  have hπ := one_lt_log_pi
  change realDigamma ((11 / 10 : ℝ) / 2) / 2 - Real.log Real.pi / 2 < -1
  norm_num only [show (11 / 10 : ℝ) / 2 = 11 / 20 by norm_num]
  linarith

/-- The combined arithmetic estimate for `S(1)`. -/
theorem S_one_lt_350 {logD S11 S32 S1 : ℝ}
    (hlogD : logD < 317)
    (hS11 : S11 < logD + 5)
    (hS32 : logD - 40 / 3 ≤ S32)
    (hthree : S1 ≤ (45 / 32) * S11 - (11 / 32) * S32) :
    S1 < 350 := by
  linarith

/-- The final positive-denominator arithmetic step, with `a = 175` already
specialized.  The displayed hypothesis is the output of the PL step at `s=1`.
-/
theorem sqrt_lt_708 {T X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : X + Y < 350)
    (hPL : Real.sqrt T * (1 / ((175 + X) * (175 + Y))) ≤
      1 / 175 + 2 / (175 : ℝ) ^ 2) :
    Real.sqrt T < 708 := by
  have hXpos : 0 < 175 + X := by linarith
  have hYpos : 0 < 175 + Y := by linarith
  have hden : 0 < (175 + X) * (175 + Y) := mul_pos hXpos hYpos
  have hprod_le : (175 + X) * (175 + Y) ≤
      (175 + (X + Y) / 2) ^ 2 := by
    nlinarith [sq_nonneg (X - Y)]
  have hu : 0 ≤ 175 + (X + Y) / 2 := by positivity
  have hu350 : 175 + (X + Y) / 2 < 350 := by linarith
  have husq : (175 + (X + Y) / 2) ^ 2 < (350 : ℝ) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hu350)
      (show 0 < 350 + (175 + (X + Y) / 2) by positivity)]
  have hprod : (175 + X) * (175 + Y) < (350 : ℝ) ^ 2 :=
    hprod_le.trans_lt husq
  have hscaled : Real.sqrt T ≤
      (1 / 175 + 2 / (175 : ℝ) ^ 2) * ((175 + X) * (175 + Y)) := by
    apply (div_le_iff₀ hden).mp
    simpa only [mul_one_div] using hPL
  calc
    Real.sqrt T ≤
        (1 / 175 + 2 / (175 : ℝ) ^ 2) * ((175 + X) * (175 + Y)) := hscaled
    _ < (1 / 175 + 2 / (175 : ℝ) ^ 2) * (350 : ℝ) ^ 2 := by
      exact mul_lt_mul_of_pos_left hprod (by norm_num)
    _ = 708 := by norm_num

assert_axioms_only realDigamma_add_one realDigamma_le_log P0_eleven_tenths_lt
  realDigamma_eleven_twentieths_upper one_lt_log_pi g_eleven_tenths_lt_neg_one
  S_one_lt_350 sqrt_lt_708

#print sig Elkies28.RouteE.realDigamma_add_one
#print sig Elkies28.RouteE.realDigamma_le_log
#print sig Elkies28.RouteE.P0_eleven_tenths_lt
#print sig Elkies28.RouteE.realDigamma_eleven_twentieths_upper
#print sig Elkies28.RouteE.one_lt_log_pi
#print sig Elkies28.RouteE.g_eleven_tenths_lt_neg_one
#print sig Elkies28.RouteE.S_one_lt_350
#print sig Elkies28.RouteE.sqrt_lt_708

#print axioms Elkies28.RouteE.realDigamma_add_one
#print axioms Elkies28.RouteE.realDigamma_le_log
#print axioms Elkies28.RouteE.P0_eleven_tenths_lt
#print axioms Elkies28.RouteE.realDigamma_eleven_twentieths_upper
#print axioms Elkies28.RouteE.one_lt_log_pi
#print axioms Elkies28.RouteE.g_eleven_tenths_lt_neg_one
#print axioms Elkies28.RouteE.S_one_lt_350
#print axioms Elkies28.RouteE.sqrt_lt_708

end Elkies28.RouteE
