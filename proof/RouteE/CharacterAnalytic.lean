import RouteE.ZeroSumLimit
import RouteE.CharacterField
import RouteE.CharacterSeries
import RouteE.DirichletBridge
import RouteE.EntireQuotient
import RouteE.GenerationTheorem
import RouteE.ExplicitConstants
import RouteE.ThreePointConcavity
import RouteE.ERHCompletedBridge
import K28Audit.AxiomCheck

/-!
# Analytic input attached to a finite class-group character

The positive-degree part of this file is independent of the character-field
construction.  The normalized quotient derivative is `Y=(Z-X)/(d-1)`, while
`S=X+Y=((d-2)X+Z)/(d-1)`.  The two Dirichlet series `qS` and `qR` are kept
separate: the former controls `S`, and the latter controls the Cayley numerator.
-/

noncomputable section

set_option maxHeartbeats 800000

open Complex Filter Function Set
open scoped Topology BigOperators NumberField

namespace Elkies28.RouteE

open RouteE.CompletedXi

private lemma charDenom_pos {d : ℕ} (hd : 2 ≤ d) : 0 < (d : ℝ) - 1 := by
  have h : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

private lemma charDenom_ne_zero {d : ℕ} (hd : 2 ≤ d) : (d : ℝ) - 1 ≠ 0 :=
  ne_of_gt (charDenom_pos hd)

private lemma charNumerator_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ (d : ℝ) - 2 := by
  have h : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- The quotient contribution, normalized to have unit pole and Gamma parts. -/
def normalizedXiY (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (s : ℂ) : ℂ :=
  (xiLogDeriv H s - xiLogDeriv K s) / (((d : ℝ) - 1 : ℝ) : ℂ)

/-- Real-abscissa form of the normalized quotient contribution. -/
def normalizedXiYReal (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (σ : ℝ) : ℝ :=
  (xiLogDerivReal H σ - xiLogDerivReal K σ) / ((d : ℝ) - 1)

/-- The degree-independent completed-xi combination `X+Y`. -/
def combinedXiSReal (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (σ : ℝ) : ℝ :=
  (((d : ℝ) - 2) * xiLogDerivReal K σ + xiLogDerivReal H σ) / ((d : ℝ) - 1)

/-- The Dirichlet series occurring in `S`, not in the Cayley numerator. -/
def combinedQStarS (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (σ : ℝ) : ℝ :=
  (((d : ℝ) - 2) * fieldQ K σ + fieldQ H σ) / ((d : ℝ) - 1)

/-- The Dirichlet series occurring in `P0-X+Y`, and hence in PL. -/
def combinedQStarR (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (σ : ℝ) : ℝ :=
  ((d : ℝ) * fieldQ K σ - fieldQ H σ) / ((d : ℝ) - 1)

/-- Finite-zero counterpart of `combinedXiSReal`. -/
def combinedXiZeroPartialSumReal
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (R σ : ℝ) : ℝ :=
  (((d : ℝ) - 2) * xiZeroPartialSumReal K R σ + xiZeroPartialSumReal H R σ) /
    ((d : ℝ) - 1)

/-- Nonnegative linear combinations preserve the finite three-point gap. -/
theorem threePoint_combinedXiZeroPartialSumReal
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (hd : 2 ≤ d) (R : ℝ)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) :
    combinedXiZeroPartialSumReal K H d R 1 ≤
      (45 / 32) * combinedXiZeroPartialSumReal K H d R (11 / 10) -
        (11 / 32) * combinedXiZeroPartialSumReal K H d R (3 / 2) := by
  have hX := threePoint_xiZeroPartialSumReal K R hERHK
  have hZ := threePoint_xiZeroPartialSumReal H R hERHH
  have hsum := add_le_add
    (mul_le_mul_of_nonneg_left hX (charNumerator_nonneg hd)) hZ
  unfold combinedXiZeroPartialSumReal
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  apply (div_le_div_iff_of_pos_right (charDenom_pos hd)).2
  convert hsum using 1 <;> ring

/-- The normalized quotient is `X+Y` also at the level of real values. -/
theorem xiLogDerivReal_add_normalizedXiYReal
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) :
    xiLogDerivReal K σ + normalizedXiYReal K H d σ = combinedXiSReal K H d σ := by
  unfold normalizedXiYReal combinedXiSReal
  field_simp [charDenom_ne_zero hd]
  <;> ring

/-- The combined three-point inequality after the radius-ordered zero-sum limit. -/
theorem threePoint_combinedXiSReal
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (hd : 2 ≤ d)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) :
    combinedXiSReal K H d 1 ≤
      (45 / 32) * combinedXiSReal K H d (11 / 10) -
        (11 / 32) * combinedXiSReal K H d (3 / 2) := by
  have hK (x : ℝ) (hx : 1 / 2 < x) :
      Tendsto (fun R : ℝ => xiZeroPartialSumReal K R x) atTop
        (𝓝 (xiLogDerivReal K x)) := by
    simpa only [xiLogDerivReal] using
      tendsto_xiZeroPartialSumReal K hERHK (x := x)
        (hERHK (by simpa using hx : 1 / 2 < (x : ℂ).re))
  have hH (x : ℝ) (hx : 1 / 2 < x) :
      Tendsto (fun R : ℝ => xiZeroPartialSumReal H R x) atTop
        (𝓝 (xiLogDerivReal H x)) := by
    simpa only [xiLogDerivReal] using
      tendsto_xiZeroPartialSumReal H hERHH (x := x)
        (hERHH (by simpa using hx : 1 / 2 < (x : ℂ).re))
  have hlim (x : ℝ) (hx : 1 / 2 < x) :
      Tendsto (fun R : ℝ => combinedXiZeroPartialSumReal K H d R x) atTop
        (𝓝 (combinedXiSReal K H d x)) := by
    exact (((hK x hx).const_mul ((d : ℝ) - 2)).add (hH x hx)).div_const ((d : ℝ) - 1)
  have hright := ((hlim (11 / 10) (by norm_num)).const_mul (45 / 32 : ℝ)).sub
    ((hlim (3 / 2) (by norm_num)).const_mul (11 / 32 : ℝ))
  apply le_of_tendsto_of_tendsto (hlim 1 (by norm_num)) hright
  filter_upwards [] with R
  exact threePoint_combinedXiZeroPartialSumReal K H d hd R hERHK hERHH

/-- Positivity of the normalized quotient contribution on the open half-plane. -/
theorem normalizedXiY_re_nonneg
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (d : ℕ) (hd : 2 ≤ d)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    {s : ℂ} (hs : 1 / 2 < s.re) : 0 ≤ (normalizedXiY K H d s).re := by
  have hgamma : ∀ z : ℂ, 1 < z.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H z * L z =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K z *
          entireQuotient K H L z := by
    intro z hz
    exact zetaGammaFactor_mul_entireQuotient_of_pos L (by linarith)
  have hdiff := xiLogDeriv_sub_re_nonneg_of_P_of_ERH' L (entireQuotient K H L)
    (differentiable_entireQuotient L hL hP) hP hgamma hERHK hERHH hs
  rw [normalizedXiY, Complex.div_ofReal_re]
  exact div_nonneg hdiff (charDenom_pos hd).le

/-- Real-abscissa positivity of the normalized quotient contribution. -/
theorem normalizedXiYReal_nonneg
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (d : ℕ) (hd : 2 ≤ d)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    {σ : ℝ} (hσ : 1 / 2 < σ) : 0 ≤ normalizedXiYReal K H d σ := by
  have h := normalizedXiY_re_nonneg L hL hP d hd hERHK hERHH
    (by simpa using hσ : 1 / 2 < (σ : ℂ).re)
  simpa only [normalizedXiYReal, normalizedXiY, xiLogDerivReal,
    Complex.div_ofReal_re, Complex.sub_re] using h

/-- At a real abscissa the normalized complex quotient is the cast of its real form. -/
theorem normalizedXiY_ofReal
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (σ : ℝ) :
    normalizedXiY K H d (σ : ℂ) = (normalizedXiYReal K H d σ : ℂ) := by
  unfold normalizedXiY normalizedXiYReal
  rw [xiLogDeriv_ofReal_eq_cast, xiLogDeriv_ofReal_eq_cast]
  push_cast
  rfl

/-- In the Dirichlet region the degree-independent combination is exactly `S`
with `qS`; no assertion is made here about the separate series `qR`. -/
theorem combinedXiSReal_eq_S
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [NumberField.IsTotallyReal K] [NumberField.IsTotallyReal H]
    (d : ℕ) (hd : 2 ≤ d) (logD : ℝ)
    (hdegK : Module.finrank ℚ K = 3)
    (hdegH : Module.finrank ℚ H = 3 * d)
    (hlogK : fieldLogDiscriminant K = logD)
    (hlogH : fieldLogDiscriminant H = (d : ℝ) * logD)
    {σ : ℝ} (hσ : 1 < σ) :
    combinedXiSReal K H d σ = S logD (combinedQStarS K H d) σ := by
  rw [combinedXiSReal, xiLogDerivReal_eq_dirichlet K hσ,
    xiLogDerivReal_eq_dirichlet H hσ, hdegK, hdegH, hlogK, hlogH]
  unfold S combinedQStarS
  push_cast
  field_simp [charDenom_ne_zero hd]
  <;> ring

/-- Analyticity of the cleared Cayley numerator with the normalized quotient. -/
theorem differentiableAt_qCayley_normalizedXiY_of_ERH
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (a : ℝ) (ha : 0 < a)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    {s : ℂ} (hs : 1 / 2 < s.re)
    (hY : 0 ≤ (normalizedXiY K H d s).re) :
    DifferentiableAt ℂ (fun z => qCayley a ((z - 1) / z) (xiLogDeriv K z)
      (normalizedXiY K H d z)) s := by
  have hKd := differentiableAt_xiLogDeriv_of_ERH K hERHK hs
  have hHd := differentiableAt_xiLogDeriv_of_ERH H hERHH hs
  have hYd : DifferentiableAt ℂ (normalizedXiY K H d) s := by
    exact (hHd.sub hKd).div_const (((d : ℝ) - 1 : ℝ) : ℂ)
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hBd : DifferentiableAt ℂ (fun z : ℂ => (z - 1) / z) s :=
    (differentiableAt_id.sub_const 1).div differentiableAt_id hs0
  have hXnon : 0 ≤ (xiLogDeriv K s).re := xiLogDeriv_re_nonneg_of_ERH K hERHK hs
  have hx0 : (a : ℂ) + xiLogDeriv K s ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith
  have hy0 : (a : ℂ) + normalizedXiY K H d s ≠ 0 := by
    intro hz
    have hr := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith
  unfold qCayley
  exact (((differentiableAt_const (1 : ℂ)).sub (hBd.pow 2)).sub
    (hBd.mul (hKd.sub hYd))).div
      (((differentiableAt_const (a : ℂ)).add hKd).mul
        ((differentiableAt_const (a : ℂ)).add hYd)) (mul_ne_zero hx0 hy0)

/-- Differentiability on the open half-plane and continuity on its closure. -/
theorem diffContOnCl_qCayley_normalizedXiY_of_ERH
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    (d : ℕ) (a : ℝ) (ha : 0 < a)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    (hY : ∀ s : ℂ, 1 / 2 < s.re → 0 ≤ (normalizedXiY K H d s).re)
    {b : ℝ} (hb : 1 / 2 < b) :
    DiffContOnCl ℂ (fun s => qCayley a ((s - 1) / s) (xiLogDeriv K s)
      (normalizedXiY K H d s)) {s : ℂ | b < s.re} := by
  constructor
  · intro s hs
    change b < s.re at hs
    exact (differentiableAt_qCayley_normalizedXiY_of_ERH K H d a ha hERHK hERHH
      (by linarith [hs]) (hY s (by linarith [hs]))).differentiableWithinAt
  · intro s hs
    have hsub : closure {z : ℂ | b < z.re} ⊆ {z : ℂ | b ≤ z.re} :=
      closure_minimal (fun z hz => by
        change b < z.re at hz
        exact le_of_lt hz)
        (isClosed_le continuous_const Complex.continuous_re)
    have hsle : b ≤ s.re := hsub hs
    exact (differentiableAt_qCayley_normalizedXiY_of_ERH K H d a ha hERHK hERHH
      (by linarith [hsle]) (hY s (by linarith [hsle]))).continuousAt.continuousWithinAt

/-- The normalized Cayley numerator is exactly `B*qR`.  This is the identity
in which `qR`, rather than `qS`, must be used. -/
theorem qCayley_normalizedXiY_eq_combinedQStarR
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [NumberField.IsTotallyReal K] [NumberField.IsTotallyReal H]
    (d : ℕ) (hd : 2 ≤ d)
    (hdegK : Module.finrank ℚ K = 3)
    (hdegH : Module.finrank ℚ H = 3 * d)
    (hlogH : fieldLogDiscriminant H = (d : ℝ) * fieldLogDiscriminant K)
    (a : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    qCayley a (((σ : ℂ) - 1) / (σ : ℂ)) (xiLogDeriv K (σ : ℂ))
        (normalizedXiY K H d (σ : ℂ)) =
      (((σ : ℂ) - 1) / (σ : ℂ)) * (combinedQStarR K H d σ : ℂ) /
        (((a : ℂ) + xiLogDeriv K (σ : ℂ)) *
          ((a : ℂ) + normalizedXiY K H d (σ : ℂ))) := by
  have hdC : (d : ℂ) - 1 ≠ 0 := by
    exact_mod_cast charDenom_ne_zero hd
  have hKxi := xiLogDeriv_ofReal_eq_dirichlet K hσ
  have hHxi := xiLogDeriv_ofReal_eq_dirichlet H hσ
  have hdifference : xiLogDeriv K (σ : ℂ) - normalizedXiY K H d (σ : ℂ) =
      (P0 σ : ℂ) - (combinedQStarR K H d σ : ℂ) := by
    rw [normalizedXiY, hKxi, hHxi, hdegK, hdegH, hlogH]
    unfold combinedQStarR
    push_cast
    field_simp [hdC]
    ring
  have hs0 : (σ : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_trans zero_lt_one hσ))
  have hs1 : (σ : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hσ))
  have hpole := sub_one_div_self_mul_poleTerm (σ : ℂ) hs0 hs1
  have hP0 : (P0 σ : ℂ) = 1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1) := by
    unfold P0
    push_cast
    ring
  have hnumerator :
      1 - (((σ : ℂ) - 1) / (σ : ℂ)) ^ 2 -
          (((σ : ℂ) - 1) / (σ : ℂ)) *
            (xiLogDeriv K (σ : ℂ) - normalizedXiY K H d (σ : ℂ)) =
        (((σ : ℂ) - 1) / (σ : ℂ)) * (combinedQStarR K H d σ : ℂ) := by
    rw [hdifference]
    calc
      1 - (((σ : ℂ) - 1) / (σ : ℂ)) ^ 2 -
            (((σ : ℂ) - 1) / (σ : ℂ)) *
              ((P0 σ : ℂ) - (combinedQStarR K H d σ : ℂ)) =
          (((σ : ℂ) - 1) / (σ : ℂ)) *
              (1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1)) -
            (((σ : ℂ) - 1) / (σ : ℂ)) *
              ((P0 σ : ℂ) - (combinedQStarR K H d σ : ℂ)) := by rw [hpole]
      _ = (((σ : ℂ) - 1) / (σ : ℂ)) * (combinedQStarR K H d σ : ℂ) := by
        rw [hP0]
        ring
  unfold qCayley
  rw [hnumerator]

/-- The `qR` majorant gives the positive-real boundedness required by PL. -/
theorem isBoundedUnder_exp_mul_qCayley_normalizedXiY
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [NumberField.IsTotallyReal K] [NumberField.IsTotallyReal H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (d : ℕ) (hd : 2 ≤ d)
    (hdegK : Module.finrank ℚ K = 3)
    (hdegH : Module.finrank ℚ H = 3 * d)
    (hlogH : fieldLogDiscriminant H = (d : ℝ) * fieldLogDiscriminant K)
    {T : ℕ} (hT : 0 < T)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    (hqR : ∀ σ : ℝ, 2 ≤ σ →
      |combinedQStarR K H d σ| ≤ 6 * rationalQ 2 * (T : ℝ) ^ (2 - σ))
    {b : ℝ} (hb : 1 / 2 < b) (_hb1 : b < 1) :
    IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ =>
      ‖Complex.exp ((x : ℂ) * (Real.log (T : ℝ) : ℂ)) *
        qCayley 175 ((((b : ℂ) + (x : ℂ)) - 1) / ((b : ℂ) + (x : ℂ)))
          (xiLogDeriv K ((b : ℂ) + (x : ℂ)))
          (normalizedXiY K H d ((b : ℂ) + (x : ℂ)))‖) := by
  apply isBoundedUnder_exp_mul_of_tail_two (T := T) (b := b)
    (Q := fun s : ℂ => qCayley 175 ((s - 1) / s) (xiLogDeriv K s)
      (normalizedXiY K H d s)) (C := 6 * rationalQ 2 / (175 : ℝ) ^ 2) hT
  intro σ hσ
  have hσ1 : 1 < σ := by linarith
  have hσhalf : 1 / 2 < (σ : ℂ).re := by
    simpa using (show 1 / 2 < σ by linarith)
  have hBnorm : ‖((σ : ℂ) - 1) / (σ : ℂ)‖ ≤ 1 :=
    norm_sub_one_div_self_le_one hσhalf.le
  have hx : 0 ≤ (xiLogDeriv K (σ : ℂ)).re :=
    xiLogDeriv_re_nonneg_of_ERH K hERHK hσhalf
  have hy : 0 ≤ (normalizedXiY K H d (σ : ℂ)).re :=
    normalizedXiY_re_nonneg L hL hP d hd hERHK hERHH hσhalf
  have hrep := qCayley_normalizedXiY_eq_combinedQStarR K H d hd
    hdegK hdegH hlogH 175 hσ1
  calc
    ‖qCayley 175 (((σ : ℂ) - 1) / (σ : ℂ)) (xiLogDeriv K (σ : ℂ))
        (normalizedXiY K H d (σ : ℂ))‖ ≤ |combinedQStarR K H d σ| / (175 : ℝ) ^ 2 :=
      norm_qCayley_le_abs_of_eq (by norm_num) hBnorm hx hy hrep
    _ ≤ (6 * rationalQ 2 * (T : ℝ) ^ (2 - σ)) / (175 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (hqR σ hσ) (by positivity)
    _ = (6 * rationalQ 2 / (175 : ℝ) ^ 2) * (T : ℝ) ^ (2 - σ) := by ring

/-- Full PL consequence for the normalized character quotient. -/
theorem pl_at_one_normalizedXiY
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [NumberField.IsTotallyReal K] [NumberField.IsTotallyReal H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (d : ℕ) (hd : 2 ≤ d)
    (hdegK : Module.finrank ℚ K = 3)
    (hdegH : Module.finrank ℚ H = 3 * d)
    (hlogH : fieldLogDiscriminant H = (d : ℝ) * fieldLogDiscriminant K)
    {T : ℕ} (hT : 0 < T)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    (hqR : ∀ σ : ℝ, 2 ≤ σ →
      |combinedQStarR K H d σ| ≤ 6 * rationalQ 2 * (T : ℝ) ^ (2 - σ)) :
    Real.sqrt (T : ℝ) *
        (1 / ((175 + xiLogDerivReal K 1) * (175 + normalizedXiYReal K H d 1))) ≤
      1 / 175 + 2 / (175 : ℝ) ^ 2 := by
  have hXnon : 0 ≤ xiLogDerivReal K 1 :=
    xiLogDeriv_re_nonneg_of_ERH K hERHK (by norm_num)
  have hYnon : 0 ≤ normalizedXiYReal K H d 1 :=
    normalizedXiYReal_nonneg L hL hP d hd hERHK hERHH (by norm_num)
  have hX1 : xiLogDeriv K (1 : ℂ) = (xiLogDerivReal K 1 : ℂ) :=
    xiLogDeriv_ofReal_eq_cast K 1
  have hY1 : normalizedXiY K H d (1 : ℂ) = (normalizedXiYReal K H d 1 : ℂ) := by
    exact normalizedXiY_ofReal K H d 1
  apply pl_at_one_of_halfPlane
    (fun s : ℂ => (s - 1) / s) (xiLogDeriv K) (normalizedXiY K H d)
    (T := T) (X := xiLogDerivReal K 1) (Y := normalizedXiYReal K H d 1)
    hT hXnon hYnon (by norm_num) hX1 hY1
  · intro b hb _hb1
    exact diffContOnCl_qCayley_normalizedXiY_of_ERH K H d 175 (by norm_num)
      hERHK hERHH
      (fun s hs => normalizedXiY_re_nonneg L hL hP d hd hERHK hERHH hs) hb
  · intro b hb _hb1 s hs
    exact norm_sub_one_div_self_le_one (by linarith [hb])
  · intro b hb _hb1 s hs
    exact xiLogDeriv_re_nonneg_of_ERH K hERHK (by linarith [hb, hs])
  · intro b hb _hb1 s hs
    exact normalizedXiY_re_nonneg L hL hP d hd hERHK hERHH (by linarith [hb, hs])
  · intro b hb hb1
    exact isBoundedUnder_exp_mul_qCayley_normalizedXiY K H L hL hP d hd
      hdegK hdegH hlogH hT hERHK hERHH hqR hb hb1

/-- Package the generic analytic facts as `GenerationAnalyticInput`.  The two
remaining scalar inputs concern `qS`; the PL input concerns `qR`. -/
def generationAnalyticInput_of_combined
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    [NumberField.IsTotallyReal K] [NumberField.IsTotallyReal H]
    (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (d : ℕ) (hd : 2 ≤ d) (logD : ℝ)
    (hdegK : Module.finrank ℚ K = 3)
    (hdegH : Module.finrank ℚ H = 3 * d)
    (hlogK : fieldLogDiscriminant K = logD)
    (hlogH : fieldLogDiscriminant H = (d : ℝ) * logD)
    {T : ℕ} (hT : 0 < T)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H) (hERHQ : CompletedXiERH ℚ)
    (hqS0 : 0 ≤ combinedQStarS K H d (11 / 10))
    (hqS6 : combinedQStarS K H d (3 / 2) ≤ 6 * rationalQ (3 / 2))
    (hqR : ∀ σ : ℝ, 2 ≤ σ →
      |combinedQStarR K H d σ| ≤ 6 * rationalQ 2 * (T : ℝ) ^ (2 - σ)) :
    GenerationAnalyticInput T logD (combinedQStarS K H d) rationalQ := by
  have hS : ∀ {σ : ℝ}, 1 < σ →
      combinedXiSReal K H d σ = S logD (combinedQStarS K H d) σ :=
    fun hσ => combinedXiSReal_eq_S K H d hd logD hdegK hdegH hlogK hlogH hσ
  have hXnon : 0 ≤ xiLogDerivReal K 1 :=
    xiLogDeriv_re_nonneg_of_ERH K hERHK (by norm_num)
  have hYnon : 0 ≤ normalizedXiYReal K H d 1 :=
    normalizedXiYReal_nonneg L hL hP d hd hERHK hERHH (by norm_num)
  have hlogH' : fieldLogDiscriminant H = (d : ℝ) * fieldLogDiscriminant K := by
    rw [hlogH, hlogK]
  refine
    { X := xiLogDerivReal K 1
      Y := normalizedXiYReal K H d 1
      S_one := combinedXiSReal K H d 1
      X_nonneg := hXnon
      Y_nonneg := hYnon
      qH_nonneg := hqS0
      qH_le_six := hqS6
      rational_nonneg := ?_
      threePoint := ?_
      sum_eq := xiLogDerivReal_add_normalizedXiYReal K H d hd 1
      pl_at_one := pl_at_one_normalizedXiY K H L hL hP d hd hdegK hdegH hlogH'
        hT hERHK hERHH hqR }
  · have h := xiLogDeriv_re_nonneg_of_ERH ℚ hERHQ
      (show 1 / 2 < ((3 / 2 : ℝ) : ℂ).re by norm_num)
    change 0 ≤ xiLogDerivReal ℚ (3 / 2) at h
    rwa [rational_xiLogDerivReal_eq (by norm_num)] at h
  · have h := threePoint_combinedXiSReal K H d hd hERHK hERHH
    rw [hS (σ := 11 / 10) (by norm_num), hS (σ := 3 / 2) (by norm_num)] at h
    exact h

section ClassCharacter

open K28Backward

local instance characterAnalyticAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- `qS` attached to a nontrivial finite class-group character. -/
def classCharacterQStarS
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (σ : ℝ) : ℝ :=
  combinedQStarS K28Cubic.K (classQuadraticH κ) (classCharacterDegree κ) σ

/-- `qR` attached to a nontrivial finite class-group character. -/
def classCharacterQStarR
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (σ : ℝ) : ℝ :=
  combinedQStarR K28Cubic.K (classQuadraticH κ) (classCharacterDegree κ) σ

/-- The averaged ray coefficient representing `qR`. -/
def classCharacterRCoeff
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (n : ℕ) : ℝ :=
  combinedCoeff K28Cubic.K (1 / ((classCharacterDegree κ : ℝ) - 1))
    (fun ψ : ↥(classCharNontrivial κ) => classCharRay κ ψ.1) n

/-- The completed-xi combination `X+Y` attached to a class character. -/
def classCharacterS
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (σ : ℝ) : ℝ :=
  combinedXiSReal K28Cubic.K (classQuadraticH κ) (classCharacterDegree κ) σ

/-- The normalized quotient derivative attached to a class character. -/
def classCharacterY
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (s : ℂ) : ℂ :=
  normalizedXiY K28Cubic.K (classQuadraticH κ) (classCharacterDegree κ) s

/-- Real-abscissa normalized quotient derivative attached to a class character. -/
def classCharacterYReal
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (σ : ℝ) : ℝ :=
  normalizedXiYReal K28Cubic.K (classQuadraticH κ) (classCharacterDegree κ) σ

private lemma ne_one_of_mem_classCharNontrivial
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    {ψ : (Gal(New.Ω/K28Cubic.K) ⧸ (classQuadraticU κ).toSubgroup) →*
      Multiplicative New.QZ} (hψ : ψ ∈ classCharNontrivial κ) : ψ ≠ 1 := by
  classical
  exact (Finset.mem_filter.mp hψ).2

private lemma classCharacterL_eq_prod_ray
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (s : ℂ) :
    classCharacterL κ s = ∏ ψ : ↥(classCharNontrivial κ),
      New.entireRayHeckeL K28Cubic.K (classCharRay κ ψ.1) s := by
  classical
  simp [classCharacterL, artinHeckeL_pullback_eq_entireRayHeckeL]
  exact (Finset.prod_attach (classCharNontrivial κ)
    (fun ψ => New.entireRayHeckeL K28Cubic.K (classCharRay κ ψ) s)).symm

/-- The exact three-point estimate for the degree-independent combination. -/
theorem threePoint_classCharacter
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (hκ : κ ≠ 1)
    (hERHK : CompletedXiERH K28Cubic.K)
    (hERHH : CompletedXiERH (classQuadraticH κ)) :
    classCharacterS κ 1 ≤ (45 / 32) * classCharacterS κ (11 / 10) -
      (11 / 32) * classCharacterS κ (3 / 2) :=
  threePoint_combinedXiSReal K28Cubic.K (classQuadraticH κ)
    (classCharacterDegree κ) (classCharacterDegree_ge_two hκ) hERHK hERHH

/-- The single-field Dirichlet expression; unlike the combination `classCharacterS`,
this does not have the degree-independent `S` normal form unless `d=2`. -/
theorem xiLogDerivReal_classCharacterH_eq_dirichlet
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ)
    {σ : ℝ} (hσ : 1 < σ) :
    xiLogDerivReal (classQuadraticH κ) σ =
      ((classCharacterDegree κ : ℝ) * k28LogDiscriminant) / 2 +
        (3 * (classCharacterDegree κ : ℝ)) * g σ + P0 σ -
          fieldQ (classQuadraticH κ) σ := by
  letI := isTotallyReal_classQuadraticH κ
  rw [xiLogDerivReal_eq_dirichlet (classQuadraticH κ) hσ,
    finrank_rat_classQuadraticH, fieldLogDiscriminant_classQuadraticH]
  push_cast
  ring

/-- The character combination is controlled by `qS`, not `qR`. -/
theorem classCharacterS_eq_S
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (hκ : κ ≠ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    classCharacterS κ σ = S k28LogDiscriminant (classCharacterQStarS κ) σ := by
  letI := isTotallyReal_classQuadraticH κ
  exact combinedXiSReal_eq_S K28Cubic.K (classQuadraticH κ)
    (classCharacterDegree κ) (classCharacterDegree_ge_two hκ) k28LogDiscriminant
    K28Cubic.finrank_K (finrank_rat_classQuadraticH κ) k28_fieldLogDiscriminant
    (fieldLogDiscriminant_classQuadraticH κ) hσ

/-- `qS` is a nonnegative combination of the two nonnegative ideal series. -/
theorem classCharacterQStarS_nonneg
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (hκ : κ ≠ 1)
    (σ : ℝ) : 0 ≤ classCharacterQStarS κ σ := by
  unfold classCharacterQStarS combinedQStarS
  exact div_nonneg
    (add_nonneg
      (mul_nonneg (charNumerator_nonneg (classCharacterDegree_ge_two hκ))
        (fieldQ_nonneg K28Cubic.K σ))
      (fieldQ_nonneg (classQuadraticH κ) σ))
    (charDenom_pos (classCharacterDegree_ge_two hκ)).le

/-- The degree comparison for both fields gives the uniform `6*qℚ` bound. -/
theorem classCharacterQStarS_le_six
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (hκ : κ ≠ 1) :
    classCharacterQStarS κ (3 / 2) ≤ 6 * rationalQ (3 / 2) := by
  have hK := fieldQ_le_finrank_rationalQ K28Cubic.K (σ := (3 / 2 : ℝ))
    (summable_dirichletTerm_fieldQ K28Cubic.K (by norm_num))
    (summable_dirichletTerm_rationalQ (by norm_num))
  rw [K28Cubic.finrank_K] at hK
  norm_num at hK
  have hH := fieldQ_le_finrank_rationalQ (classQuadraticH κ) (σ := (3 / 2 : ℝ))
    (summable_dirichletTerm_fieldQ (classQuadraticH κ) (by norm_num))
    (summable_dirichletTerm_rationalQ (by norm_num))
  rw [finrank_rat_classQuadraticH] at hH
  push_cast at hH
  have hnum := add_le_add
    (mul_le_mul_of_nonneg_left hK
      (charNumerator_nonneg (classCharacterDegree_ge_two hκ))) hH
  unfold classCharacterQStarS combinedQStarS
  apply (div_le_iff₀ (charDenom_pos (classCharacterDegree_ge_two hκ))).2
  calc
    ((classCharacterDegree κ : ℝ) - 2) * fieldQ K28Cubic.K (3 / 2) +
        fieldQ (classQuadraticH κ) (3 / 2) ≤
      ((classCharacterDegree κ : ℝ) - 2) * (3 * rationalQ (3 / 2)) +
        (3 * (classCharacterDegree κ : ℝ)) * rationalQ (3 / 2) := hnum
    _ = 6 * rationalQ (3 / 2) * ((classCharacterDegree κ : ℝ) - 1) := by ring

/-- Positivity of the normalized character quotient on the open half-plane. -/
theorem classCharacterY_re_nonneg
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (hκ : κ ≠ 1)
    (hERHK : CompletedXiERH K28Cubic.K)
    (hERHH : CompletedXiERH (classQuadraticH κ))
    {s : ℂ} (hs : 1 / 2 < s.re) : 0 ≤ (classCharacterY κ s).re :=
  normalizedXiY_re_nonneg (classCharacterL κ) (differentiable_classCharacterL κ)
    (fun s hs => classCharacter_P_factorization κ s hs)
    (classCharacterDegree κ) (classCharacterDegree_ge_two hκ) hERHK hERHH hs

/-- Real-axis positivity of the normalized character quotient. -/
theorem classCharacterYReal_nonneg
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (hκ : κ ≠ 1)
    (hERHK : CompletedXiERH K28Cubic.K)
    (hERHH : CompletedXiERH (classQuadraticH κ))
    {σ : ℝ} (hσ : 1 / 2 < σ) : 0 ≤ classCharacterYReal κ σ :=
  normalizedXiYReal_nonneg (classCharacterL κ) (differentiable_classCharacterL κ)
    (fun s hs => classCharacter_P_factorization κ s hs)
    (classCharacterDegree κ) (classCharacterDegree_ge_two hκ) hERHK hERHH hσ

/-- Product factorization identifies `qR` with the averaged ray Dirichlet series. -/
theorem classCharacterQStarR_eq_dirichletQ
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (hκ : κ ≠ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    classCharacterQStarR κ σ = dirichletQ (classCharacterRCoeff κ) σ := by
  classical
  let χ := fun ψ : ↥(classCharNontrivial κ) => classCharRay κ ψ.1
  have hm : ∀ ψ : ↥(classCharNontrivial κ), classCharRayMod κ ψ.1 ≠ ⊥ :=
    fun ψ => classCharRayMod_ne_bot κ ψ.1
  have hnon : ∀ ψ : ↥(classCharNontrivial κ), ¬(χ ψ).IsPrincipal := by
    intro ψ
    exact classCharRay_nonprincipal κ (ne_one_of_mem_classCharNontrivial ψ.2)
  have hnorm : ∀ ψ : ↥(classCharNontrivial κ),
      ∀ I : Ideal (𝓞 K28Cubic.K), ‖χ ψ I‖ ≤ 1 :=
    fun ψ I => norm_classCharRay_le_one κ ψ.1 I
  have hfactor : ∀ z : ℂ, 1 < z.re →
      dedekindP (classQuadraticH κ) z = dedekindP K28Cubic.K z *
        ∏ ψ : ↥(classCharNontrivial κ),
          New.entireRayHeckeL K28Cubic.K (χ ψ) z := by
    intro z hz
    change ElkiesAnalyticInterface.P (classQuadraticH κ) z =
      ElkiesAnalyticInterface.P K28Cubic.K z *
        ∏ ψ : ↥(classCharNontrivial κ),
          New.entireRayHeckeL K28Cubic.K (classCharRay κ ψ.1) z
    rw [classCharacter_P_factorization κ z hz, classCharacterL_eq_prod_ray]
  have hqH := fieldQ_eq_add_rayRealQ_of_factorization_prod K28Cubic.K
    (classQuadraticH κ) χ hm hnon hnorm hfactor hσ
  have hsum : ∀ ψ : ↥(classCharNontrivial κ),
      Summable (dirichletTerm (rayReCoeff K28Cubic.K (χ ψ)) σ) :=
    fun ψ => summable_dirichletTerm_rayReCoeff K28Cubic.K (χ ψ)
      (hm ψ) (hnon ψ) (hnorm ψ) hσ
  unfold classCharacterRCoeff
  rw [dirichletQ_combinedCoeff K28Cubic.K _ χ hsum
    (summable_dirichletTerm_fieldQ K28Cubic.K hσ)]
  unfold classCharacterQStarR combinedQStarR
  rw [hqH]
  field_simp [charDenom_ne_zero (classCharacterDegree_ge_two hκ)]
  ring

/-- The small-prime hypothesis gives the exact exponential `qR` tail. -/
theorem classCharacterQStarR_tail
    {T : ℕ} (hT : 0 < T)
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (hκ : κ ≠ 1)
    (hsmall : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < T → κ v.classGroupMk = 1)
    {σ : ℝ} (hσ : 2 ≤ σ) :
    |classCharacterQStarR κ σ| ≤ 6 * rationalQ 2 * (T : ℝ) ^ (2 - σ) := by
  classical
  rw [classCharacterQStarR_eq_dirichletQ κ hκ (by linarith)]
  unfold classCharacterRCoeff
  let χ := fun ψ : ↥(classCharNontrivial κ) => classCharRay κ ψ.1
  have hcard : Fintype.card ↥(classCharNontrivial κ) = classCharacterDegree κ - 1 := by
    simpa using card_classCharNontrivial κ
  have hnorm : ∀ ψ, ∀ I : Ideal (𝓞 K28Cubic.K), ‖χ ψ I‖ ≤ 1 :=
    fun ψ I => norm_classCharRay_le_one κ ψ.1 I
  have hzero : ∀ ψ n, n < T →
      New.vonMangoldtRay K28Cubic.K (χ ψ) n =
        (New.vonMangoldtK K28Cubic.K n : ℂ) :=
    fun ψ n hn => classCharRay_vonMangoldt_eq_of_small hsmall hn ψ.1
  exact abs_dirichletQ_combinedCoeff_le K28Cubic.K _ χ K28Cubic.finrank_K
    (classCharacterDegree_ge_two hκ) rfl hcard hnorm (by omega) hσ hzero
    (summable_dirichletTerm_fieldQ K28Cubic.K (by norm_num))
    (summable_dirichletTerm_rationalQ (by norm_num))

/-- The complete scalar analytic input at the certified cutoff. -/
def classCharGenerationAnalyticInput
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (hκ : κ ≠ 1)
    (hsmall : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < 501264 → κ v.classGroupMk = 1)
    (hERHK : CompletedXiERH K28Cubic.K)
    (hERHH : CompletedXiERH (classQuadraticH κ))
    (hERHQ : CompletedXiERH ℚ) :
    GenerationAnalyticInput 501264 k28LogDiscriminant (classCharacterQStarS κ) rationalQ := by
  letI := isTotallyReal_classQuadraticH κ
  refine generationAnalyticInput_of_combined K28Cubic.K (classQuadraticH κ)
    (classCharacterL κ) (differentiable_classCharacterL κ)
    (fun s hs => classCharacter_P_factorization κ s hs)
    (classCharacterDegree κ) (classCharacterDegree_ge_two hκ) k28LogDiscriminant
    K28Cubic.finrank_K (finrank_rat_classQuadraticH κ) k28_fieldLogDiscriminant
    (fieldLogDiscriminant_classQuadraticH κ) (T := 501264) (by norm_num)
    hERHK hERHH hERHQ (classCharacterQStarS_nonneg κ hκ _)
    (classCharacterQStarS_le_six κ hκ) ?_
  intro σ hσ
  exact classCharacterQStarR_tail (by norm_num) κ hκ hsmall hσ

/-- No nontrivial class character can kill every small prime class at `708^2`. -/
theorem no_classCharacterObstruction_501264
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) (hκ : κ ≠ 1)
    (hsmall : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < 501264 → κ v.classGroupMk = 1)
    (hERHK : CompletedXiERH K28Cubic.K)
    (hERHH : CompletedXiERH (classQuadraticH κ))
    (hERHQ : CompletedXiERH ℚ) : False := by
  have h := (classCharGenerationAnalyticInput κ hκ hsmall hERHK hERHH hERHQ).sqrt_lt_708
    k28LogDiscriminant_lt_317
  have hsqrt : Real.sqrt (501264 : ℝ) = 708 := by
    rw [show (501264 : ℝ) = (708 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  change Real.sqrt (501264 : ℝ) < 708 at h
  rw [hsqrt] at h
  exact (lt_irrefl 708 h)

end ClassCharacter

#print sig normalizedXiY
#print sig normalizedXiYReal
#print sig combinedXiSReal
#print sig combinedQStarS
#print sig combinedQStarR
#print sig combinedXiZeroPartialSumReal
#print sig threePoint_combinedXiZeroPartialSumReal
#print sig xiLogDerivReal_add_normalizedXiYReal
#print sig threePoint_combinedXiSReal
#print sig normalizedXiY_re_nonneg
#print sig normalizedXiYReal_nonneg
#print sig normalizedXiY_ofReal
#print sig combinedXiSReal_eq_S
#print sig differentiableAt_qCayley_normalizedXiY_of_ERH
#print sig diffContOnCl_qCayley_normalizedXiY_of_ERH
#print sig qCayley_normalizedXiY_eq_combinedQStarR
#print sig isBoundedUnder_exp_mul_qCayley_normalizedXiY
#print sig pl_at_one_normalizedXiY
#print sig generationAnalyticInput_of_combined
#print sig classCharacterQStarS
#print sig classCharacterQStarR
#print sig classCharacterS
#print sig classCharacterY
#print sig classCharacterYReal
#print sig threePoint_classCharacter
#print sig xiLogDerivReal_classCharacterH_eq_dirichlet
#print sig classCharacterS_eq_S
#print sig classCharacterQStarS_nonneg
#print sig classCharacterQStarS_le_six
#print sig classCharacterY_re_nonneg
#print sig classCharacterYReal_nonneg
#print sig classCharacterRCoeff
#print sig classCharacterQStarR_eq_dirichletQ
#print sig classCharacterQStarR_tail
#print sig classCharGenerationAnalyticInput
#print sig no_classCharacterObstruction_501264

assert_axioms_only normalizedXiY normalizedXiYReal combinedXiSReal
  combinedQStarS combinedQStarR combinedXiZeroPartialSumReal
  threePoint_combinedXiZeroPartialSumReal xiLogDerivReal_add_normalizedXiYReal
  threePoint_combinedXiSReal normalizedXiY_re_nonneg normalizedXiYReal_nonneg
assert_axioms_only normalizedXiY_ofReal combinedXiSReal_eq_S
  differentiableAt_qCayley_normalizedXiY_of_ERH diffContOnCl_qCayley_normalizedXiY_of_ERH
  qCayley_normalizedXiY_eq_combinedQStarR isBoundedUnder_exp_mul_qCayley_normalizedXiY
  pl_at_one_normalizedXiY generationAnalyticInput_of_combined
assert_axioms_only classCharacterQStarS classCharacterQStarR classCharacterS
  classCharacterY classCharacterYReal threePoint_classCharacter
  xiLogDerivReal_classCharacterH_eq_dirichlet classCharacterS_eq_S
  classCharacterQStarS_nonneg classCharacterQStarS_le_six
  classCharacterY_re_nonneg classCharacterYReal_nonneg
assert_axioms_only classCharacterRCoeff classCharacterQStarR_eq_dirichletQ
  classCharacterQStarR_tail classCharGenerationAnalyticInput no_classCharacterObstruction_501264

end Elkies28.RouteE
