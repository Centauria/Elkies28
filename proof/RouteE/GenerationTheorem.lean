import RouteE.ExplicitConstants
import RouteE.QuadraticObstruction
import RouteE.ExponentialGapQ
import RouteE.ERHZeroFreeBridge
import OrdinaryMinkowskiGeneration
import K28BDFConstantCertificate
import K28Audit.AxiomCheck

/-!
# Conditional analytic generation bound for Route E

This file separates the proved arithmetic assembly from the analytic zero-product
input.  The structure `GenerationAnalyticInput` contains only the scalar facts
which remain to be obtained from completed xi, ERH, and the Dirichlet series.
No field below asserts those facts unconditionally.

The nonnegative Dirichlet series and the two estimates at `11/10` and `3/2`
are proved here.  In particular, the `S(3/2)` lower bound uses the nonnegative
rational completed-xi logarithmic derivative, rather than an unproved numerical
bound on the full rational Dirichlet series.
-/

noncomputable section

open Set Filter
open scoped NumberField BigOperators Topology

namespace Elkies28.RouteE

local instance generationTheoremAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- One term of a real Dirichlet series, written with `Real.rpow`. -/
def dirichletTerm (a : ℕ → ℝ) (σ : ℝ) (n : ℕ) : ℝ :=
  a n * (n : ℝ) ^ (-σ)

/-- The real Dirichlet series attached to a sequence of coefficients. -/
def dirichletQ (a : ℕ → ℝ) (σ : ℝ) : ℝ :=
  ∑' n : ℕ, dirichletTerm a σ n

/-- The positive Dirichlet series `-ζ_F'/ζ_F`, grouped by ideal norm. -/
def fieldQ (F : Type) [Field F] [NumberField F] (σ : ℝ) : ℝ :=
  dirichletQ (New.vonMangoldtK F) σ

/-- The rational-field comparison series `q_ℚ`. -/
def rationalQ (σ : ℝ) : ℝ :=
  dirichletQ (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) σ

/-- The real logarithmic derivative of completed xi in the Dirichlet-region
normalization used by the explicit estimates. -/
def S (logD : ℝ) (q : ℝ → ℝ) (σ : ℝ) : ℝ :=
  logD + 6 * g σ + P0 σ - q σ

/-- Nonnegative coefficients give a nonnegative Dirichlet sum, without any
summability assumption (an unconvergent real `tsum` is zero). -/
theorem dirichletQ_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (σ : ℝ) :
    0 ≤ dirichletQ a σ := by
  apply tsum_nonneg
  intro n
  exact mul_nonneg (ha n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- The ideal von Mangoldt series of a number field is nonnegative. -/
theorem fieldQ_nonneg (F : Type) [Field F] [NumberField F] (σ : ℝ) :
    0 ≤ fieldQ F σ := by
  exact dirichletQ_nonneg (New.vonMangoldtK_nonneg F) σ

/-- Termwise comparison of two summable real Dirichlet series. -/
theorem dirichletQ_le_of_le {a b : ℕ → ℝ} {σ : ℝ}
    (ha : Summable (dirichletTerm a σ)) (hb : Summable (dirichletTerm b σ))
    (hab : ∀ n, a n ≤ b n) : dirichletQ a σ ≤ dirichletQ b σ := by
  apply ha.tsum_le_tsum _ hb
  intro n
  exact mul_le_mul_of_nonneg_right (hab n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Pulling a positive constant through a real Dirichlet sum needs no
summability hypothesis. -/
theorem dirichletQ_const_mul (c : ℝ) (a : ℕ → ℝ) (σ : ℝ) :
    dirichletQ (fun n => c * a n) σ = c * dirichletQ a σ := by
  unfold dirichletQ dirichletTerm
  rw [← tsum_mul_left]
  congr 1
  funext n
  ring

/-- A Dirichlet series with coefficients supported at least `T` has the
standard dyadic majorant at `σ≥2`.  This is the elementary tail estimate used
for the weighted real-axis PL hypothesis. -/
theorem abs_dirichletQ_le_shift {a A : ℕ → ℝ} {T : ℕ} {σ : ℝ}
    (hT : 1 ≤ T) (hσ : 2 ≤ σ)
    (hA0 : ∀ n, 0 ≤ A n) (hAa : ∀ n, |a n| ≤ A n)
    (hzero : ∀ n, n < T → a n = 0)
    (hA2 : Summable (dirichletTerm A 2)) :
    |dirichletQ a σ| ≤ (T : ℝ) ^ (2 - σ) * dirichletQ A 2 := by
  have hpoint (n : ℕ) : ‖dirichletTerm a σ n‖ ≤
      (T : ℝ) ^ (2 - σ) * dirichletTerm A 2 n := by
    by_cases hn : n < T
    · rw [dirichletTerm, hzero n hn, zero_mul, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)
        (mul_nonneg (hA0 n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    · have hTn : T ≤ n := Nat.le_of_not_gt hn
      have hn0 : 0 < n := by omega
      have hT0 : 0 < T := by omega
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn0
      have hTpos : 0 < (T : ℝ) := by exact_mod_cast hT0
      have hpow : (n : ℝ) ^ (-σ) ≤
          (T : ℝ) ^ (2 - σ) * (n : ℝ) ^ (-2 : ℝ) := by
        rw [show -σ = (2 - σ) + (-2 : ℝ) by ring, Real.rpow_add hnpos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hTpos (Nat.cast_le.mpr hTn) (by linarith))
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [dirichletTerm, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      calc
        |a n| * (n : ℝ) ^ (-σ) ≤ A n * (n : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right (hAa n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ ≤ A n * ((T : ℝ) ^ (2 - σ) * (n : ℝ) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (hA0 n)
        _ = (T : ℝ) ^ (2 - σ) * dirichletTerm A 2 n := by
          unfold dirichletTerm
          ring
  have hscaled : Summable (fun n => (T : ℝ) ^ (2 - σ) * dirichletTerm A 2 n) :=
    Summable.mul_left _ hA2
  have hnorm : Summable (fun n => ‖dirichletTerm a σ n‖) :=
    hscaled.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
  unfold dirichletQ
  rw [← Real.norm_eq_abs]
  calc
    ‖∑' n, dirichletTerm a σ n‖ ≤ ∑' n, ‖dirichletTerm a σ n‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, (T : ℝ) ^ (2 - σ) * dirichletTerm A 2 n :=
      hnorm.tsum_le_tsum hpoint hscaled
    _ = (T : ℝ) ^ (2 - σ) * ∑' n, dirichletTerm A 2 n := tsum_mul_left

/-- For any number field, the ideal von Mangoldt coefficients are bounded by
the field degree times `Λ`.  Summability is an explicit input. -/
theorem fieldQ_le_finrank_rationalQ (F : Type) [Field F] [NumberField F]
    {σ : ℝ}
    (hF : Summable (dirichletTerm (New.vonMangoldtK F) σ))
    (hQ : Summable (dirichletTerm
      (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) σ)) :
    fieldQ F σ ≤ (Module.finrank ℚ F : ℝ) * rationalQ σ := by
  unfold fieldQ rationalQ
  rw [← dirichletQ_const_mul]
  apply dirichletQ_le_of_le hF _ _
  · have h := Summable.mul_left (Module.finrank ℚ F : ℝ) hQ
    apply h.congr
    intro n
    unfold dirichletTerm
    ring
  · intro n
    exact New.vonMangoldtK_le_finrank_mul_vonMangoldt F n

/-- Degree-six specialization of the coefficient comparison. -/
theorem fieldQ_le_six_rationalQ (F : Type) [Field F] [NumberField F]
    (hdegree : Module.finrank ℚ F = 6) {σ : ℝ}
    (hF : Summable (dirichletTerm (New.vonMangoldtK F) σ))
    (hQ : Summable (dirichletTerm
      (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) σ)) :
    fieldQ F σ ≤ 6 * rationalQ σ := by
  simpa only [hdegree, Nat.cast_ofNat] using fieldQ_le_finrank_rationalQ F hF hQ

/-- The real coefficient of `q_K-q_χ` on the real axis. -/
def rayDifferenceCoeff (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m) (n : ℕ) : ℝ :=
  New.vonMangoldtK K n - (New.vonMangoldtRay K χ n).re

/-- The correct absolute coefficient majorant is `2 Λ_K`, not `q_H`. -/
theorem abs_rayDifferenceCoeff_le_two (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hχ : ∀ v : New.FinPlace K, ‖χ v.asIdeal‖ ≤ 1) (n : ℕ) :
    |rayDifferenceCoeff K χ n| ≤ 2 * New.vonMangoldtK K n := by
  unfold rayDifferenceCoeff
  calc
    |New.vonMangoldtK K n - (New.vonMangoldtRay K χ n).re| ≤
        |New.vonMangoldtK K n| + |(New.vonMangoldtRay K χ n).re| := abs_sub _ _
    _ = New.vonMangoldtK K n + |(New.vonMangoldtRay K χ n).re| := by
      rw [abs_of_nonneg (New.vonMangoldtK_nonneg K n)]
    _ ≤ New.vonMangoldtK K n + ‖New.vonMangoldtRay K χ n‖ := by
      linarith [Complex.abs_re_le_norm (New.vonMangoldtRay K χ n)]
    _ ≤ New.vonMangoldtK K n + New.vonMangoldtK K n := by
      linarith [New.norm_vonMangoldtRay_le K hχ n]
    _ = 2 * New.vonMangoldtK K n := by ring

/-- The K28 ray-difference tail, with the sharp fixed constant
`6 q_ℚ(2) T^(2-σ)`.  The only analytic inputs are summability at `2`, the
character unit-modulus bound, and coefficient cancellation below `T`. -/
theorem k28_abs_rayDifferenceQ_le {m : Ideal (𝓞 K28Cubic.K)}
    (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m)
    {T : ℕ} {σ : ℝ} (hT : 1 ≤ T) (hσ : 2 ≤ σ)
    (hχ : ∀ v : New.FinPlace K28Cubic.K, ‖χ v.asIdeal‖ ≤ 1)
    (hzero : ∀ n, n < T →
      New.vonMangoldtRay K28Cubic.K χ n = (New.vonMangoldtK K28Cubic.K n : ℂ))
    (hK2 : Summable (dirichletTerm (New.vonMangoldtK K28Cubic.K) 2))
    (hQ2 : Summable (dirichletTerm
      (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) 2)) :
    |dirichletQ (rayDifferenceCoeff K28Cubic.K χ) σ| ≤
      6 * rationalQ 2 * (T : ℝ) ^ (2 - σ) := by
  have hA0 (n : ℕ) : 0 ≤ 2 * New.vonMangoldtK K28Cubic.K n :=
    mul_nonneg (by norm_num) (New.vonMangoldtK_nonneg _ _)
  have hA2 : Summable (dirichletTerm
      (fun n => 2 * New.vonMangoldtK K28Cubic.K n) 2) := by
    apply (Summable.mul_left 2 hK2).congr
    intro n
    unfold dirichletTerm
    ring
  have hz (n : ℕ) (hn : n < T) : rayDifferenceCoeff K28Cubic.K χ n = 0 := by
    unfold rayDifferenceCoeff
    rw [hzero n hn]
    simp
  have htail := abs_dirichletQ_le_shift hT hσ hA0
    (abs_rayDifferenceCoeff_le_two K28Cubic.K χ hχ) hz hA2
  rw [dirichletQ_const_mul] at htail
  have hKQ := fieldQ_le_finrank_rationalQ K28Cubic.K hK2 hQ2
  rw [K28Cubic.finrank_K] at hKQ
  calc
    |dirichletQ (rayDifferenceCoeff K28Cubic.K χ) σ| ≤
        (T : ℝ) ^ (2 - σ) * (2 * fieldQ K28Cubic.K 2) := htail
    _ ≤ (T : ℝ) ^ (2 - σ) * (2 * (3 * rationalQ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hKQ (by norm_num))
        (Real.rpow_nonneg (Nat.cast_nonneg T) _)
    _ = 6 * rationalQ 2 * (T : ℝ) ^ (2 - σ) := by ring

/-- The explicit upper estimate at `11/10`; no lower bound on `q` is needed
beyond nonnegativity. -/
theorem S_eleven_tenths_lt (logD : ℝ) (q : ℝ → ℝ)
    (hq : 0 ≤ q (11 / 10)) : S logD q (11 / 10) < logD + 5 := by
  have hg := g_eleven_tenths_lt_neg_one
  have hP := P0_eleven_tenths_lt
  unfold S
  linarith

/-- At `3/2`, `q_H ≤ 6 q_ℚ` and `0 ≤ P0+g-q_ℚ` yield exactly
`logD - 40/3 ≤ S(3/2)`. -/
theorem S_three_halves_lower (logD : ℝ) (qH qQ : ℝ → ℝ)
    (hq : qH (3 / 2) ≤ 6 * qQ (3 / 2))
    (hR : 0 ≤ P0 (3 / 2) + g (3 / 2) - qQ (3 / 2)) :
    logD - 40 / 3 ≤ S logD qH (3 / 2) := by
  have hP : P0 (3 / 2) = 8 / 3 := by norm_num [P0]
  unfold S
  rw [hP]
  linarith

/-- If the cleared numerator has the expected `B*(q_K-q_χ)` form on the real
axis, the Cayley reciprocal estimate reduces its norm to the scalar tail. -/
theorem norm_qCayley_le_abs_of_eq {a : ℝ} (ha : 0 < a)
    {B x y : ℂ} {q : ℝ} (hB : ‖B‖ ≤ 1)
    (hx : 0 ≤ x.re) (hy : 0 ≤ y.re)
    (hrep : qCayley a B x y = B * (q : ℂ) / (((a : ℂ) + x) * ((a : ℂ) + y))) :
    ‖qCayley a B x y‖ ≤ |q| / a ^ 2 := by
  rw [hrep]
  calc
    ‖B * (q : ℂ) / (((a : ℂ) + x) * ((a : ℂ) + y))‖ =
        ‖B‖ * |q| * ‖((a : ℂ) + x)⁻¹‖ * ‖((a : ℂ) + y)⁻¹‖ := by
      rw [div_eq_mul_inv, mul_inv]
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      ring
    _ ≤ 1 * |q| * (1 / a) * (1 / a) := by
      gcongr
      exact norm_inv_add_le ha hx
      exact norm_inv_add_le ha hy
    _ = |q| / a ^ 2 := by field_simp [ha.ne']

/-- The exact real-axis `Q` tail needed for PL.  The representation hypothesis
is the only remaining algebraic identity connecting `qCayley` with the two
logarithmic derivatives. -/
theorem k28_norm_qCayley_ray_tail_le {a : ℝ} (ha : 0 < a)
    {m : Ideal (𝓞 K28Cubic.K)}
    (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m)
    {B x y : ℂ} {T : ℕ} {σ : ℝ} (hT : 1 ≤ T) (hσ : 2 ≤ σ)
    (hB : ‖B‖ ≤ 1) (hx : 0 ≤ x.re) (hy : 0 ≤ y.re)
    (hrep : qCayley a B x y =
      B * (dirichletQ (rayDifferenceCoeff K28Cubic.K χ) σ : ℂ) /
        (((a : ℂ) + x) * ((a : ℂ) + y)))
    (hχ : ∀ v : New.FinPlace K28Cubic.K, ‖χ v.asIdeal‖ ≤ 1)
    (hzero : ∀ n, n < T →
      New.vonMangoldtRay K28Cubic.K χ n = (New.vonMangoldtK K28Cubic.K n : ℂ))
    (hK2 : Summable (dirichletTerm (New.vonMangoldtK K28Cubic.K) 2))
    (hQ2 : Summable (dirichletTerm
      (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) 2)) :
    ‖qCayley a B x y‖ ≤
      (6 * rationalQ 2 * (T : ℝ) ^ (2 - σ)) / a ^ 2 := by
  calc
    ‖qCayley a B x y‖ ≤
        |dirichletQ (rayDifferenceCoeff K28Cubic.K χ) σ| / a ^ 2 :=
      norm_qCayley_le_abs_of_eq ha hB hx hy hrep
    _ ≤ (6 * rationalQ 2 * (T : ℝ) ^ (2 - σ)) / a ^ 2 := by
      exact div_le_div_of_nonneg_right
        (k28_abs_rayDifferenceQ_le χ hT hσ hχ hzero hK2 hQ2) (sq_pos_of_pos ha).le

/-- A `T^(2-σ)` tail gives the positive-real boundedness hypothesis of PL.
The eventual bound is `C*T^(2-b)`; no uniformity in `b` is needed. -/
theorem isBoundedUnder_exp_mul_of_tail_two {T : ℕ} {b C : ℝ} {Q : ℂ → ℂ}
    (hT : 0 < T)
    (hQ : ∀ σ : ℝ, 2 ≤ σ → ‖Q (σ : ℂ)‖ ≤ C * (T : ℝ) ^ (2 - σ)) :
    IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ =>
      ‖Complex.exp ((x : ℂ) * (Real.log (T : ℝ) : ℂ)) *
        Q ((b : ℂ) + (x : ℂ))‖) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  apply isBoundedUnder_of_eventually_le (a := C * (T : ℝ) ^ (2 - b))
  filter_upwards [eventually_ge_atTop (2 - b)] with x hx
  have hσ : 2 ≤ b + x := by linarith
  have htail := hQ (b + x) hσ
  simp only [Complex.ofReal_add] at htail
  rw [norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hexp : Real.exp (x * Real.log (T : ℝ)) = (T : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos hTpos]
    congr 1
    ring
  calc
    Real.exp (x * Real.log (T : ℝ)) * ‖Q ((b : ℂ) + (x : ℂ))‖ =
        (T : ℝ) ^ x * ‖Q ((b : ℂ) + (x : ℂ))‖ := by rw [hexp]
    _ ≤ (T : ℝ) ^ x * (C * (T : ℝ) ^ (2 - (b + x))) :=
      mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg hTpos.le _)
    _ = C * (T : ℝ) ^ (2 - b) := by
      calc
        (T : ℝ) ^ x * (C * (T : ℝ) ^ (2 - (b + x))) =
            C * ((T : ℝ) ^ x * (T : ℝ) ^ (2 - (b + x))) := by ring
        _ = C * (T : ℝ) ^ (x + (2 - (b + x))) := by rw [Real.rpow_add hTpos]
        _ = C * (T : ℝ) ^ (2 - b) := by congr 2; ring

/-- Take `b ↓ 1/2` in bounds with weight `T^(1-b)`.  Restricting to
`1/2 < b < 1` is exactly the range in which `z=1-b` lies in the right
half-plane. -/
theorem sqrt_mul_le_of_forall_b {T M C : ℝ} (hT : 0 < T)
    (h : ∀ b : ℝ, 1 / 2 < b → b < 1 → T ^ (1 - b) * C ≤ M) :
    Real.sqrt T * C ≤ M := by
  have hcont : ContinuousAt (fun b : ℝ => T ^ (1 - b)) (1 / 2) := by
    exact (Real.continuousAt_const_rpow hT.ne').comp
      (continuousAt_const.sub continuousAt_id)
  have htend : Tendsto (fun b : ℝ => T ^ (1 - b) * C)
      (𝓝[>] (1 / 2)) (𝓝 (Real.sqrt T * C)) := by
    have hmul : Tendsto (fun b : ℝ => T ^ (1 - b) * C) (𝓝 (1 / 2))
        (𝓝 (T ^ (1 - (1 / 2 : ℝ)) * C)) :=
      (hcont.mul (show ContinuousAt (fun _ : ℝ => C) (1 / 2) from continuousAt_const)).tendsto
    have hmul' := hmul.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 / 2 : ℝ)))
    convert hmul' using 1 <;> norm_num [Real.sqrt_eq_rpow]
  apply le_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with b hb hb1
  exact h b hb hb1

/-- At `s=1`, the Möbius factor vanishes and the exact Cayley numerator is
one.  No separate removable-singularity argument is needed. -/
theorem qCayley_zero (a : ℝ) (x y : ℂ) :
    qCayley a 0 x y = 1 / (((a : ℂ) + x) * ((a : ℂ) + y)) := by
  simp [qCayley]

/-- Real values of `Q(1)`, including its positive denominator. -/
theorem norm_qCayley_zero_real {a x y : ℝ} (ha : 0 < a)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖qCayley a 0 (x : ℂ) (y : ℂ)‖ = 1 / ((a + x) * (a + y)) := by
  have hax : 0 < a + x := by linarith
  have hay : 0 < a + y := by linarith
  rw [qCayley_zero, norm_div, norm_mul, norm_one,
    show (a : ℂ) + (x : ℂ) = ((a + x : ℝ) : ℂ) by norm_num,
    show (a : ℂ) + (y : ℂ) = ((a + y : ℝ) : ℂ) by norm_num]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hax, abs_of_pos hay]

/-- Convert the uniform bounds for `1/2 < b < 1` into the limiting weighted
value of `Q(1)`. -/
theorem sqrt_inverse_mul_le_of_forall_b {T : ℕ} {X Y C : ℝ}
    (hT : 0 < T) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ b : ℝ, 1 / 2 < b → b < 1 →
      (T : ℝ) ^ (1 - b) * ‖qCayley 175 0 (X : ℂ) (Y : ℂ)‖ ≤ C) :
    Real.sqrt (T : ℝ) * (1 / ((175 + X) * (175 + Y))) ≤ C := by
  rw [← norm_qCayley_zero_real (by norm_num : (0 : ℝ) < 175) hX hY]
  exact sqrt_mul_le_of_forall_b (by exact_mod_cast hT) h

/-- Exponential form of the preceding limit, matching `F_b(z)=e^(z log T)Q(b+z)`
at `z=1-b`. -/
theorem sqrt_inverse_mul_le_of_exp_bounds {T : ℕ} {X Y C : ℝ}
    (hT : 0 < T) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ b : ℝ, 1 / 2 < b → b < 1 →
      Real.exp ((1 - b) * Real.log (T : ℝ)) *
        ‖qCayley 175 0 (X : ℂ) (Y : ℂ)‖ ≤ C) :
    Real.sqrt (T : ℝ) * (1 / ((175 + X) * (175 + Y))) ≤ C := by
  apply sqrt_inverse_mul_le_of_forall_b hT hX hY
  intro b hb hb1
  have hpow : (T : ℝ) ^ (1 - b) = Real.exp ((1 - b) * Real.log (T : ℝ)) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hT)]
    congr 1
    ring
  rw [hpow]
  exact h b hb hb1

/-- Specialize the existing half-plane theorem to `z=1-b`, so that its value is
taken at `s=1`. -/
theorem exp_mul_norm_qCayley_at_one (B X Y : ℂ → ℂ) {T : ℕ} {b : ℝ}
    (_hb : 1 / 2 < b) (hb1 : b < 1)
    (hQdiff : DiffContOnCl ℂ (fun s => qCayley 175 (B s) (X s) (Y s))
      {s : ℂ | b < s.re})
    (hB : ∀ s : ℂ, b ≤ s.re → ‖B s‖ ≤ 1)
    (hX : ∀ s : ℂ, b ≤ s.re → 0 ≤ (X s).re)
    (hY : ∀ s : ℂ, b ≤ s.re → 0 ≤ (Y s).re)
    (hreal : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ =>
      ‖Complex.exp ((x : ℂ) * (Real.log (T : ℝ) : ℂ)) *
        qCayley 175 (B ((b : ℂ) + (x : ℂ))) (X ((b : ℂ) + (x : ℂ)))
          (Y ((b : ℂ) + (x : ℂ)))‖)) :
    Real.exp ((1 - b) * Real.log (T : ℝ)) *
      ‖qCayley 175 (B 1) (X 1) (Y 1)‖ ≤ 1 / 175 + 2 / (175 : ℝ) ^ 2 := by
  have hz : 0 ≤ ((1 - b : ℝ) : ℂ).re := by simp; linarith
  have h := exp_mul_norm_qCayley_le B X Y (a := 175) (b := b)
    (ell := Real.log (T : ℝ)) (by norm_num) hQdiff hB hX hY hreal hz
  have hsum : (b : ℂ) + ((1 - b : ℝ) : ℂ) = 1 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
      ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.one_im, add_zero]
  simpa only [Complex.ofReal_re, hsum] using h

/-- Full PL-to-`pl_at_one` bridge.  The five quantified hypotheses are exactly
those of `exp_mul_norm_qCayley_le`; the three value hypotheses identify `B,X,Y`
at `s=1`. -/
theorem pl_at_one_of_halfPlane (B Xf Yf : ℂ → ℂ) {T : ℕ} {X Y : ℝ}
    (hT : 0 < T) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hB1 : B 1 = 0) (hX1 : Xf 1 = (X : ℂ)) (hY1 : Yf 1 = (Y : ℂ))
    (hQdiff : ∀ b : ℝ, 1 / 2 < b → b < 1 →
      DiffContOnCl ℂ (fun s => qCayley 175 (B s) (Xf s) (Yf s))
        {s : ℂ | b < s.re})
    (hB : ∀ b : ℝ, 1 / 2 < b → b < 1 →
      ∀ s : ℂ, b ≤ s.re → ‖B s‖ ≤ 1)
    (hXf : ∀ b : ℝ, 1 / 2 < b → b < 1 →
      ∀ s : ℂ, b ≤ s.re → 0 ≤ (Xf s).re)
    (hYf : ∀ b : ℝ, 1 / 2 < b → b < 1 →
      ∀ s : ℂ, b ≤ s.re → 0 ≤ (Yf s).re)
    (hreal : ∀ b : ℝ, 1 / 2 < b → b < 1 →
      IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ =>
        ‖Complex.exp ((x : ℂ) * (Real.log (T : ℝ) : ℂ)) *
          qCayley 175 (B ((b : ℂ) + (x : ℂ))) (Xf ((b : ℂ) + (x : ℂ)))
            (Yf ((b : ℂ) + (x : ℂ)))‖)) :
    Real.sqrt (T : ℝ) * (1 / ((175 + X) * (175 + Y))) ≤
      1 / 175 + 2 / (175 : ℝ) ^ 2 := by
  apply sqrt_inverse_mul_le_of_exp_bounds hT hX hY
  intro b hb hb1
  have h := exp_mul_norm_qCayley_at_one B Xf Yf (T := T) hb hb1
    (hQdiff b hb hb1) (hB b hb hb1) (hXf b hb hb1) (hYf b hb hb1) (hreal b hb hb1)
  simpa only [hB1, hX1, hY1] using h

/-- The scalar analytic facts still to be supplied by the completed-xi and PL
modules.  `X,Y` are the values at `s=1`; `qH,qQ` are real Dirichlet series.
`S_one` is the regular value of the completed-xi logarithmic derivative at `1`,
not `S logD qH 1`: the separate `P0` and `qH` expressions have poles there.
The final field is exactly the output needed by `ExplicitConstants.sqrt_lt_708`.
-/
structure GenerationAnalyticInput (T : ℕ) (logD : ℝ) (qH qQ : ℝ → ℝ) where
  X : ℝ
  Y : ℝ
  S_one : ℝ
  X_nonneg : 0 ≤ X
  Y_nonneg : 0 ≤ Y
  qH_nonneg : 0 ≤ qH (11 / 10)
  qH_le_six : qH (3 / 2) ≤ 6 * qQ (3 / 2)
  rational_nonneg : 0 ≤ P0 (3 / 2) + g (3 / 2) - qQ (3 / 2)
  threePoint : S_one ≤
    (45 / 32) * S logD qH (11 / 10) - (11 / 32) * S logD qH (3 / 2)
  sum_eq : X + Y = S_one
  pl_at_one : Real.sqrt (T : ℝ) * (1 / ((175 + X) * (175 + Y))) ≤
    1 / 175 + 2 / (175 : ℝ) ^ 2

namespace GenerationAnalyticInput

variable {T : ℕ} {logD : ℝ} {qH qQ : ℝ → ℝ}

/-- The three-point estimate and the two explicit Dirichlet estimates imply
`S(1)<350`. -/
theorem S_one_lt_350 (A : GenerationAnalyticInput T logD qH qQ)
    (hlogD : logD < 317) : A.S_one < 350 := by
  exact Elkies28.RouteE.S_one_lt_350 hlogD
    (S_eleven_tenths_lt logD qH A.qH_nonneg)
    (S_three_halves_lower logD qH qQ A.qH_le_six A.rational_nonneg)
    A.threePoint

/-- The complete arithmetic endpoint, conditional only on the scalar analytic
input record and the discriminant estimate. -/
theorem sqrt_lt_708 (A : GenerationAnalyticInput T logD qH qQ)
    (hlogD : logD < 317) : Real.sqrt (T : ℝ) < 708 := by
  apply Elkies28.RouteE.sqrt_lt_708 A.X_nonneg A.Y_nonneg _ A.pl_at_one
  rw [A.sum_eq]
  exact A.S_one_lt_350 hlogD

end GenerationAnalyticInput

/-- The exact logarithm of the certified K28 field discriminant. -/
def k28LogDiscriminant : ℝ := Real.log (K28Cubic.Dfield : ℝ)

/-- The existing rational discriminant certificate is stronger than `<317`. -/
theorem k28LogDiscriminant_lt_317 : k28LogDiscriminant < 317 := by
  have h := K28BDFConstantCertificate.log_K28_discriminant_upper
  unfold k28LogDiscriminant
  norm_num at h ⊢
  exact h.trans (by norm_num)

/-- The analytic input specialized to the quadratic field selected by an
obstruction.  The `fieldQ` factor is therefore the actual degree-six Dedekind
Dirichlet series, not an arbitrary positive sequence. -/
abbrev K28GenerationAnalyticInput {T : ℕ} (O : QuadraticObstruction T) :=
  GenerationAnalyticInput T k28LogDiscriminant
    (fieldQ (K28Backward.classQuadraticH O.κ)) rationalQ

/-- An entire-function ERH witness in the exact form consumed by
`P_ne_zero_of_entire_erh_witness`. -/
structure EntireERHWitness (F : Type) [Field F] [NumberField F] where
  g : ℂ → ℂ
  differentiable : Differentiable ℂ g
  series : ∀ s : ℂ, 1 < s.re →
    g s = (s - 1) * NumberField.dedekindZeta F s
  critical : ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2

/-- No quadratic obstruction can survive at `T=708²` once its specialized
analytic input has been supplied. -/
theorem no_quadraticObstruction_501264
    (hcore : ∀ O : QuadraticObstruction 501264, K28GenerationAnalyticInput O) :
    QuadraticObstruction 501264 → False := by
  intro O
  have h := (hcore O).sqrt_lt_708 k28LogDiscriminant_lt_317
  have hsqrt : Real.sqrt (501264 : ℝ) = 708 := by
    rw [show (501264 : ℝ) = (708 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  change Real.sqrt (501264 : ℝ) < 708 at h
  rw [hsqrt] at h
  exact (lt_irrefl 708 h)

/-- BDF-class generation modulo squares at `501264`, conditional on the
analytic core for every possible quadratic obstruction. -/
theorem twoSpan_smallPrimeClasses_501264_of_analytic
    (hcore : ∀ O : QuadraticObstruction 501264, K28GenerationAnalyticInput O) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 501264) = ⊤ := by
  rcases k28_twoSpan_or_quadraticObstruction 501264 with h | h
  · exact h
  · obtain ⟨O⟩ := h
    exact (no_quadraticObstruction_501264 hcore O).elim

/-- The same conclusion for the prime-norm (degree-one) factor base.  The
rewrite uses the already-proved equality of the BDF and prime-norm two-spans;
no analytic argument is applied to the wrong class set. -/
theorem twoSpan_primeNormSmallPrimeClasses_501264_of_analytic
    (hcore : ∀ O : QuadraticObstruction 501264, K28GenerationAnalyticInput O) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul '' K28BFDCoverage.primeNormSmallPrimeClasses
        K28Cubic.K 501264) = ⊤ := by
  rw [← OrdinaryGeneration.k28_twoSpan_smallPrimeClasses_eq_primeNorm]
  exact twoSpan_smallPrimeClasses_501264_of_analytic hcore

/-- ERH-witness form of the generation theorem.  The final hypothesis is the
remaining E2 analytic bridge: it must construct the scalar input from the ERH
witnesses for the base, selected quadratic field, and rational field. -/
theorem twoSpan_smallPrimeClasses_501264
    (hK : EntireERHWitness K28Cubic.K)
    (hQ : EntireERHWitness ℚ)
    (hH : ∀ O : QuadraticObstruction 501264,
      EntireERHWitness (K28Backward.classQuadraticH O.κ))
    (hcore : ∀ O : QuadraticObstruction 501264,
      EntireERHWitness K28Cubic.K →
      EntireERHWitness (K28Backward.classQuadraticH O.κ) →
      EntireERHWitness ℚ → K28GenerationAnalyticInput O) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 501264) = ⊤ := by
  apply twoSpan_smallPrimeClasses_501264_of_analytic
  intro O
  exact hcore O hK (hH O) hQ

#print sig Elkies28.RouteE.dirichletQ_nonneg
#print sig Elkies28.RouteE.fieldQ_nonneg
#print sig Elkies28.RouteE.dirichletQ_le_of_le
#print sig Elkies28.RouteE.dirichletQ_const_mul
#print sig Elkies28.RouteE.abs_dirichletQ_le_shift
#print sig Elkies28.RouteE.fieldQ_le_finrank_rationalQ
#print sig Elkies28.RouteE.fieldQ_le_six_rationalQ
#print sig Elkies28.RouteE.k28_abs_rayDifferenceQ_le
#print sig Elkies28.RouteE.k28_norm_qCayley_ray_tail_le
#print sig Elkies28.RouteE.isBoundedUnder_exp_mul_of_tail_two
#print sig Elkies28.RouteE.S_eleven_tenths_lt
#print sig Elkies28.RouteE.S_three_halves_lower
#print sig Elkies28.RouteE.sqrt_mul_le_of_forall_b
#print sig Elkies28.RouteE.norm_qCayley_zero_real
#print sig Elkies28.RouteE.sqrt_inverse_mul_le_of_exp_bounds
#print sig Elkies28.RouteE.exp_mul_norm_qCayley_at_one
#print sig Elkies28.RouteE.pl_at_one_of_halfPlane
#print sig Elkies28.RouteE.GenerationAnalyticInput.S_one_lt_350
#print sig Elkies28.RouteE.GenerationAnalyticInput.sqrt_lt_708
#print sig Elkies28.RouteE.k28LogDiscriminant_lt_317
#print sig Elkies28.RouteE.no_quadraticObstruction_501264
#print sig Elkies28.RouteE.twoSpan_smallPrimeClasses_501264_of_analytic
#print sig Elkies28.RouteE.twoSpan_primeNormSmallPrimeClasses_501264_of_analytic
#print sig Elkies28.RouteE.twoSpan_smallPrimeClasses_501264

assert_axioms_only Elkies28.RouteE.dirichletQ_nonneg
  Elkies28.RouteE.fieldQ_nonneg Elkies28.RouteE.dirichletQ_le_of_le
  Elkies28.RouteE.dirichletQ_const_mul Elkies28.RouteE.abs_dirichletQ_le_shift
  Elkies28.RouteE.fieldQ_le_finrank_rationalQ Elkies28.RouteE.fieldQ_le_six_rationalQ
  Elkies28.RouteE.abs_rayDifferenceCoeff_le_two Elkies28.RouteE.k28_abs_rayDifferenceQ_le
  Elkies28.RouteE.norm_qCayley_le_abs_of_eq Elkies28.RouteE.k28_norm_qCayley_ray_tail_le
  Elkies28.RouteE.isBoundedUnder_exp_mul_of_tail_two
  Elkies28.RouteE.S_eleven_tenths_lt Elkies28.RouteE.S_three_halves_lower
  Elkies28.RouteE.sqrt_mul_le_of_forall_b Elkies28.RouteE.qCayley_zero
  Elkies28.RouteE.norm_qCayley_zero_real Elkies28.RouteE.sqrt_inverse_mul_le_of_forall_b
  Elkies28.RouteE.sqrt_inverse_mul_le_of_exp_bounds Elkies28.RouteE.exp_mul_norm_qCayley_at_one
  Elkies28.RouteE.pl_at_one_of_halfPlane
  Elkies28.RouteE.GenerationAnalyticInput.S_one_lt_350
  Elkies28.RouteE.GenerationAnalyticInput.sqrt_lt_708
  Elkies28.RouteE.k28LogDiscriminant_lt_317
  Elkies28.RouteE.no_quadraticObstruction_501264
  Elkies28.RouteE.twoSpan_smallPrimeClasses_501264_of_analytic
  Elkies28.RouteE.twoSpan_primeNormSmallPrimeClasses_501264_of_analytic
  Elkies28.RouteE.twoSpan_smallPrimeClasses_501264

#print axioms Elkies28.RouteE.GenerationAnalyticInput.sqrt_lt_708
#print axioms Elkies28.RouteE.pl_at_one_of_halfPlane
#print axioms Elkies28.RouteE.k28_norm_qCayley_ray_tail_le
#print axioms Elkies28.RouteE.twoSpan_smallPrimeClasses_501264_of_analytic
#print axioms Elkies28.RouteE.twoSpan_smallPrimeClasses_501264

end Elkies28.RouteE
