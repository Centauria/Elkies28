import RouteE.CompletedXi
import RouteE.HadamardTruncation
import K28Audit.AxiomCheck

/-!
# Zero-location and quotient interfaces for the completed xi function

This file contains the part of the E2 positivity argument which does not depend
on the Hadamard truncation limit.  The right-half-plane zero-free hypothesis is
kept explicit as `CompletedXiERH`.  Likewise, quotient factorizations are proved
from an entire factor and an identity on `Re s > 1`; a factorization of the
uncompleted functions `P` is not silently confused with one of completed xi.
-/

noncomputable section

open Complex Filter
open scoped ComplexConjugate Topology

namespace Elkies28.RouteE

open RouteE.CompletedXi

variable (F : Type) [Field F] [NumberField F]

/-- Extended RH for the actual pole-removed completed Dedekind xi function. -/
def CompletedXiERH : Prop :=
  ∀ {s : ℂ}, 1 / 2 < s.re → completedXi F s ≠ 0

/-- A centered zero in the right half-plane contradicts `CompletedXiERH`. -/
theorem centeredXi_ne_zero_of_re_pos (hERH : CompletedXiERH F)
    {z : ℂ} (hz : 0 < z.re) : centeredXi F z ≠ 0 := by
  apply hERH (s := (1 / 2 : ℂ) + z)
  simpa using hz

/-- Under ERH, every zero of the centered function is purely imaginary. -/
theorem centeredXi_zero_re_eq_zero (hERH : CompletedXiERH F)
    {z : ℂ} (hz : centeredXi F z = 0) : z.re = 0 := by
  rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
  · exfalso
    have hzneg : centeredXi F (-z) = 0 := by
      rw [centeredXi_neg]
      exact hz
    exact centeredXi_ne_zero_of_re_pos F hERH (by simpa using neg_pos.mpr hneg) hzneg
  · exact hzero
  · exact False.elim (centeredXi_ne_zero_of_re_pos F hERH hpos hz)

/-- Zeros of the even centered function occur in opposite pairs. -/
theorem centeredXi_zero_neg {z : ℂ} (hz : centeredXi F z = 0) :
    centeredXi F (-z) = 0 := by
  rw [centeredXi_neg]
  exact hz

/-- Conjugation symmetry of the logarithmic derivative, including its formal
value at zeros (where the quotient is defined using zero division). -/
theorem xiLogDeriv_conj (s : ℂ) :
    conj (xiLogDeriv F (conj s)) = xiLogDeriv F s := by
  have hfun : conj ∘ completedXi F ∘ conj = completedXi F := by
    funext w
    exact completedXi_conj F w
  have hd := congrArg deriv hfun
  rw [deriv_conj_conj] at hd
  have hderiv : conj (deriv (completedXi F) (conj s)) = deriv (completedXi F) s := by
    exact congrFun hd s
  unfold xiLogDeriv
  rw [map_div₀, hderiv, completedXi_conj]

/-- The logarithmic derivative is real-valued on the whole real axis. -/
theorem xiLogDeriv_ofReal_im (x : ℝ) : (xiLogDeriv F (x : ℂ)).im = 0 := by
  have h := xiLogDeriv_conj F (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

theorem xiLogDeriv_ofReal (x : ℝ) :
    ∃ y : ℝ, xiLogDeriv F (x : ℂ) = (y : ℂ) := by
  refine ⟨(xiLogDeriv F (x : ℂ)).re, ?_⟩
  apply Complex.ext
  · simp
  · simp [xiLogDeriv_ofReal_im F x]

/-- An entire factorization on `Re s > 1` extends to a global factorization. -/
theorem completedXi_eq_mul_of_right
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s) :
    completedXi H = fun s => completedXi K s * B s := by
  apply AnalyticOnNhd.eq_of_eventuallyEq
    ((xi_differentiable H).differentiableOn.analyticOnNhd isOpen_univ)
    (((xi_differentiable K).mul hB).differentiableOn.analyticOnNhd isOpen_univ)
    (z₀ := (2 : ℂ))
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by norm_num : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with s hs
  exact hfac s hs

private theorem entire_analyticOrderAt_ne_top {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  intro htop
  apply hf0
  exact (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
    (fun w => hf.analyticAt w)).mp htop

/-- The actual completed xi function has finite analytic order at every point. -/
theorem completedXi_analyticOrderAt_ne_top (z : ℂ) :
    analyticOrderAt (completedXi F) z ≠ ⊤ := by
  apply entire_analyticOrderAt_ne_top (xi_differentiable F) _ z
  intro hzero
  have h := congrFun hzero 1
  exact xi_one_ne_zero F (by simpa using h)

/-- Additivity of analytic order gives the zero-multiplicity comparison for a
completed-xi quotient.  This is the `ℕ∞`-valued form. -/
theorem analyticOrderAt_completedXi_le
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (z : ℂ) :
    analyticOrderAt (completedXi K) z ≤ analyticOrderAt (completedXi H) z := by
  have hglobal := completedXi_eq_mul_of_right B hB hfac
  rw [hglobal]
  change analyticOrderAt (completedXi K) z ≤
    analyticOrderAt ((completedXi K) * B) z
  rw [analyticOrderAt_mul ((xi_differentiable K).analyticAt z) (hB.analyticAt z)]
  exact le_add_of_nonneg_right (by simp)

/-- Natural-number multiplicities satisfy the same comparison when the entire
quotient is not the zero function. -/
theorem analyticOrderNatAt_completedXi_le
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B) (hB0 : B ≠ 0)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (z : ℂ) :
    analyticOrderNatAt (completedXi K) z ≤ analyticOrderNatAt (completedXi H) z := by
  have hglobal := completedXi_eq_mul_of_right B hB hfac
  have hBtop := entire_analyticOrderAt_ne_top hB hB0 z
  rw [hglobal]
  change analyticOrderNatAt (completedXi K) z ≤
    analyticOrderNatAt ((completedXi K) * B) z
  rw [analyticOrderNatAt_mul ((xi_differentiable K).analyticAt z) (hB.analyticAt z)
    (completedXi_analyticOrderAt_ne_top K z) hBtop]
  exact Nat.le_add_right _ _

/-- On the convergence half-plane, completed xi is the gamma factor times the
pole-cleared, but otherwise uncompleted, function `P`. -/
theorem xi_eq_gamma_mul_P {s : ℂ} (hs : 1 < s.re) :
    completedXi F s = s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor F s *
      ElkiesAnalyticInterface.P F s := by
  rw [xi_eq_completed F hs, ElkiesAnalyticInterface.P_series hs]
  ring

/-- Bridge an uncompleted `P_H = P_K * L` factorization to completed xi.  The
second hypothesis is exactly the gamma-times-`L` identity needed for the
quotient; no entireness or nonvanishing of the raw gamma ratio is assumed. -/
theorem completedXi_mul_factor_of_P
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    {s : ℂ} (hs : 1 < s.re) : completedXi H s = completedXi K s * B s := by
  rw [xi_eq_gamma_mul_P H hs, xi_eq_gamma_mul_P K hs, hP s hs]
  calc
    s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s *
        (ElkiesAnalyticInterface.P K s * L s) =
      s * ElkiesAnalyticInterface.P K s *
        (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s) := by ring
    _ = s * ElkiesAnalyticInterface.P K s *
        (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s) := by
      rw [hgamma s hs]
    _ = s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s *
        ElkiesAnalyticInterface.P K s * B s := by ring

/-- Multiplicity comparison starting directly from `P_H = P_K * L`.  The
entire function `B` and `hgamma` are the precise extra completed-gamma quotient
input; entireness of `L` alone does not supply them. -/
theorem analyticOrderAt_completedXi_le_of_P
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    (z : ℂ) :
    analyticOrderAt (completedXi K) z ≤ analyticOrderAt (completedXi H) z := by
  exact analyticOrderAt_completedXi_le B hB
    (fun s hs => completedXi_mul_factor_of_P L B hP hgamma hs) z

/-- Natural-multiplicity form of `analyticOrderAt_completedXi_le_of_P`. -/
theorem analyticOrderNatAt_completedXi_le_of_P
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ) (hB : Differentiable ℂ B) (hB0 : B ≠ 0)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    (z : ℂ) :
    analyticOrderNatAt (completedXi K) z ≤ analyticOrderNatAt (completedXi H) z := by
  exact analyticOrderNatAt_completedXi_le B hB hB0
    (fun s hs => completedXi_mul_factor_of_P L B hP hgamma hs) z

/-- Centering at `1/2` commutes with taking the logarithmic derivative. -/
theorem logDeriv_centeredXi (z : ℂ) :
    logDeriv (centeredXi F) z = xiLogDeriv F (1 / 2 + z) := by
  have hd := (xi_differentiable F (1 / 2 + z)).hasDerivAt.comp z
    ((hasDerivAt_const z (1 / 2 : ℂ)).add (hasDerivAt_id z))
  simp only [zero_add, mul_one] at hd
  change deriv (centeredXi F) z / centeredXi F z =
    deriv (completedXi F) (1 / 2 + z) / completedXi F (1 / 2 + z)
  rw [show deriv (centeredXi F) z = deriv (completedXi F) (1 / 2 + z) from hd.deriv]
  rfl

/-- A paired-zero expansion of the actual centered xi function gives
nonnegative real part for its logarithmic derivative in the right half-plane.
This is deliberately an explicit representation hypothesis: ERH locates the
zeros, while the Hadamard expansion is a separate analytic input. -/
theorem xiLogDeriv_re_nonneg_of_pairedZero {m₀ : ℕ}
    {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ}
    (h : PairedZeroLogDerivRepresentation (centeredXi F) m₀ γ m)
    {z : ℂ} (hz : 0 < z.re) :
    0 ≤ (xiLogDeriv F (1 / 2 + z)).re := by
  have hnonneg := re_logDeriv_nonneg_of_pairedZero h hz
  rw [logDeriv_centeredXi] at hnonneg
  exact hnonneg

/-- For an entire quotient `B`, a paired-zero expansion of its centered
function gives nonnegative real part for the difference of logarithmic
derivatives.  ERH is used to justify the product formula for `logDeriv`; it is
not asserted to imply the Hadamard expansion by itself. -/
theorem xiLogDeriv_sub_re_nonneg_of_pairedZero
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hfac : ∀ s : ℂ, 1 < s.re → completedXi H s = completedXi K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    {m₀ : ℕ} {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ}
    (hrep : PairedZeroLogDerivRepresentation
      (fun z => B (1 / 2 + z)) m₀ γ m)
    {z : ℂ} (hz : 0 < z.re) :
    0 ≤ (xiLogDeriv H (1 / 2 + z) - xiLogDeriv K (1 / 2 + z)).re := by
  have hglobal := completedXi_eq_mul_of_right B hB hfac
  have hcenter : centeredXi H = fun z => centeredXi K z * B (1 / 2 + z) := by
    funext w
    exact congrFun hglobal (1 / 2 + w)
  have hK : centeredXi K z ≠ 0 := centeredXi_ne_zero_of_re_pos K hERHK hz
  have hH : centeredXi H z ≠ 0 := centeredXi_ne_zero_of_re_pos H hERHH hz
  have hB0 : B (1 / 2 + z) ≠ 0 := by
    intro hzero
    apply hH
    rw [congrFun hcenter z]
    exact mul_eq_zero_of_right _ hzero
  have hBdiff : DifferentiableAt ℂ (fun w : ℂ => B (1 / 2 + w)) z :=
    (hB (1 / 2 + z)).comp z
      ((differentiable_const (1 / 2 : ℂ)).add differentiable_id).differentiableAt
  have hmul := logDeriv_mul z hK hB0
    (centeredXi_differentiable K z) hBdiff
  have hid : xiLogDeriv H (1 / 2 + z) =
      xiLogDeriv K (1 / 2 + z) + logDeriv (fun w => B (1 / 2 + w)) z := by
    rw [← logDeriv_centeredXi, ← logDeriv_centeredXi, hcenter]
    exact hmul
  have hnonneg := re_logDeriv_nonneg_of_pairedZero hrep hz
  rw [hid]
  simp only [Complex.add_re, Complex.sub_re]
  linarith

/-- The real-valued form of `xiLogDeriv` on the real axis. -/
def xiLogDerivReal (σ : ℝ) : ℝ := (xiLogDeriv F (σ : ℂ)).re

/-- Real-abscissa form of right-half-plane positivity. -/
theorem xiLogDerivReal_nonneg_of_pairedZero {m₀ : ℕ}
    {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ}
    (hrep : PairedZeroLogDerivRepresentation (centeredXi F) m₀ γ m)
    {σ : ℝ} (hσ : 1 / 2 < σ) : 0 ≤ xiLogDerivReal F σ := by
  have h := xiLogDeriv_re_nonneg_of_pairedZero F hrep
    (z := ((σ - 1 / 2 : ℝ) : ℂ)) (by simp; linarith)
  norm_num [xiLogDerivReal] at h ⊢
  exact h

/-- Quotient positivity starting from the uncompleted quadratic factorization.
As in the multiplicity theorem, the entire completed quotient and its
paired-zero expansion remain explicit hypotheses. -/
theorem xiLogDeriv_sub_re_nonneg_of_P_pairedZero
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    {m₀ : ℕ} {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ}
    (hrep : PairedZeroLogDerivRepresentation
      (fun z => B (1 / 2 + z)) m₀ γ m)
    {z : ℂ} (hz : 0 < z.re) :
    0 ≤ (xiLogDeriv H (1 / 2 + z) - xiLogDeriv K (1 / 2 + z)).re := by
  exact xiLogDeriv_sub_re_nonneg_of_pairedZero B hB
    (fun s hs => completedXi_mul_factor_of_P L B hP hgamma hs)
    hERHK hERHH hrep hz

/-- Real-abscissa quotient positivity, including the value `Y(1)` used in the
generation input. -/
theorem xiLogDerivReal_sub_nonneg_of_P_pairedZero
    {K H : Type} [Field K] [NumberField K] [Field H] [NumberField H]
    (L B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hP : ∀ s : ℂ, 1 < s.re →
      ElkiesAnalyticInterface.P H s = ElkiesAnalyticInterface.P K s * L s)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor H s * L s =
        DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * B s)
    (hERHK : CompletedXiERH K) (hERHH : CompletedXiERH H)
    {m₀ : ℕ} {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ}
    (hrep : PairedZeroLogDerivRepresentation
      (fun z => B (1 / 2 + z)) m₀ γ m)
    {σ : ℝ} (hσ : 1 / 2 < σ) :
    0 ≤ xiLogDerivReal H σ - xiLogDerivReal K σ := by
  have h := xiLogDeriv_sub_re_nonneg_of_P_pairedZero L B hB hP hgamma
    hERHK hERHH hrep (z := ((σ - 1 / 2 : ℝ) : ℂ)) (by simp; linarith)
  norm_num [xiLogDerivReal] at h ⊢
  exact h

/-- The decomposition `X + Y = S(1)` is definitional arithmetic once `X` and
`Y` are the two displayed logarithmic-derivative values. -/
theorem xiLogDerivReal_add_sub (K H : Type)
    [Field K] [NumberField K] [Field H] [NumberField H] (σ : ℝ) :
    xiLogDerivReal K σ + (xiLogDerivReal H σ - xiLogDerivReal K σ) =
      xiLogDerivReal H σ := by
  ring

/-- The exact three-point inequality for `S(σ) = xiLogDeriv F σ` at
`σ = 1, 11/10, 3/2`. -/
theorem threePoint_xiLogDerivReal_of_pairedZero {m₀ : ℕ}
    {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ}
    (hrep : PairedZeroLogDerivRepresentation (centeredXi F) m₀ γ m) :
    xiLogDerivReal F 1 ≤ (45 / 32) * xiLogDerivReal F (11 / 10) -
      (11 / 32) * xiLogDerivReal F (3 / 2) := by
  have h := threePoint_logDeriv_of_pairedZero hrep
  rw [logDeriv_centeredXi, logDeriv_centeredXi, logDeriv_centeredXi] at h
  norm_num [xiLogDerivReal] at h ⊢
  exact h

/-- Three-point inequality in the explicit Dirichlet-region normalization.
The identity away from `σ=1` is kept as a separate hypothesis so that the two
individual pole terms are never evaluated at `σ=1`. -/
theorem threePoint_S_of_pairedZero {m₀ : ℕ}
    {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ}
    (Sfun : ℝ → (ℝ → ℝ) → ℝ → ℝ) (logD : ℝ) (q : ℝ → ℝ)
    (hrep : PairedZeroLogDerivRepresentation (centeredXi F) m₀ γ m)
    (hS : ∀ {σ : ℝ}, 1 < σ → xiLogDerivReal F σ = Sfun logD q σ) :
    xiLogDerivReal F 1 ≤ (45 / 32) * Sfun logD q (11 / 10) -
      (11 / 32) * Sfun logD q (3 / 2) := by
  rw [← hS (by norm_num : (1 : ℝ) < 11 / 10),
    ← hS (by norm_num : (1 : ℝ) < 3 / 2)]
  exact threePoint_xiLogDerivReal_of_pairedZero F hrep

#print sig CompletedXiERH
#print sig centeredXi_ne_zero_of_re_pos
#print sig centeredXi_zero_re_eq_zero
#print sig centeredXi_zero_neg
#print sig xiLogDeriv_conj
#print sig xiLogDeriv_ofReal_im
#print sig xiLogDeriv_ofReal
#print sig completedXi_eq_mul_of_right
#print sig completedXi_analyticOrderAt_ne_top
#print sig analyticOrderAt_completedXi_le
#print sig analyticOrderNatAt_completedXi_le
#print sig xi_eq_gamma_mul_P
#print sig completedXi_mul_factor_of_P
#print sig analyticOrderAt_completedXi_le_of_P
#print sig analyticOrderNatAt_completedXi_le_of_P
#print sig logDeriv_centeredXi
#print sig xiLogDeriv_re_nonneg_of_pairedZero
#print sig xiLogDeriv_sub_re_nonneg_of_pairedZero
#print sig xiLogDerivReal
#print sig xiLogDerivReal_nonneg_of_pairedZero
#print sig xiLogDeriv_sub_re_nonneg_of_P_pairedZero
#print sig xiLogDerivReal_sub_nonneg_of_P_pairedZero
#print sig xiLogDerivReal_add_sub
#print sig threePoint_xiLogDerivReal_of_pairedZero
#print sig threePoint_S_of_pairedZero

#print axioms CompletedXiERH
#print axioms centeredXi_ne_zero_of_re_pos
#print axioms centeredXi_zero_re_eq_zero
#print axioms centeredXi_zero_neg
#print axioms xiLogDeriv_conj
#print axioms xiLogDeriv_ofReal_im
#print axioms xiLogDeriv_ofReal
#print axioms completedXi_eq_mul_of_right
#print axioms completedXi_analyticOrderAt_ne_top
#print axioms analyticOrderAt_completedXi_le
#print axioms analyticOrderNatAt_completedXi_le
#print axioms xi_eq_gamma_mul_P
#print axioms completedXi_mul_factor_of_P
#print axioms analyticOrderAt_completedXi_le_of_P
#print axioms analyticOrderNatAt_completedXi_le_of_P
#print axioms logDeriv_centeredXi
#print axioms xiLogDeriv_re_nonneg_of_pairedZero
#print axioms xiLogDeriv_sub_re_nonneg_of_pairedZero
#print axioms xiLogDerivReal
#print axioms xiLogDerivReal_nonneg_of_pairedZero
#print axioms xiLogDeriv_sub_re_nonneg_of_P_pairedZero
#print axioms xiLogDerivReal_sub_nonneg_of_P_pairedZero
#print axioms xiLogDerivReal_add_sub
#print axioms threePoint_xiLogDerivReal_of_pairedZero
#print axioms threePoint_S_of_pairedZero

assert_axioms_only CompletedXiERH centeredXi_ne_zero_of_re_pos centeredXi_zero_re_eq_zero
  centeredXi_zero_neg xiLogDeriv_conj xiLogDeriv_ofReal_im xiLogDeriv_ofReal
  completedXi_eq_mul_of_right completedXi_analyticOrderAt_ne_top
  analyticOrderAt_completedXi_le analyticOrderNatAt_completedXi_le
  xi_eq_gamma_mul_P completedXi_mul_factor_of_P
  analyticOrderAt_completedXi_le_of_P analyticOrderNatAt_completedXi_le_of_P
  logDeriv_centeredXi xiLogDeriv_re_nonneg_of_pairedZero
  xiLogDeriv_sub_re_nonneg_of_pairedZero
  xiLogDerivReal xiLogDerivReal_nonneg_of_pairedZero
  xiLogDeriv_sub_re_nonneg_of_P_pairedZero
  xiLogDerivReal_sub_nonneg_of_P_pairedZero xiLogDerivReal_add_sub
  threePoint_xiLogDerivReal_of_pairedZero
  threePoint_S_of_pairedZero

end Elkies28.RouteE
