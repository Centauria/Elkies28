import RouteE.ZeroPositivity
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Data.ZMod.Basic

/-!
# Finite zero divisors for center-at-one truncation

The naive reciprocal product is used only away from the finite zero set.  The
actual `truncatedXi` is the meromorphic normal-form regularization of the
corresponding signed divisor; this avoids the zero-division convention making a
naive quotient identically zero at a removable point.
-/

noncomputable section

open Complex Filter Function Set Metric
open scoped Topology

namespace Elkies28.RouteE

open RouteE.CompletedXi

variable (F : Type) [Field F] [NumberField F]

/-- The signed exponent of the factorized rational function which removes the
zeros of completed xi in the closed ball about `1`. -/
def xiSignedMultiplicity (R : ℝ) (ρ : ℂ) : ℤ :=
  if completedXi F ρ = 0 ∧ dist ρ 1 ≤ R then
    (analyticOrderNatAt (completedXi F) ρ : ℤ)
  else 0

/-- The zeros in the closed ball have finite support. -/
theorem xiSignedMultiplicity_finite (R : ℝ) :
    (xiSignedMultiplicity F R).support.Finite := by
  have hc : completedXi F ⁻¹' {0}ᶜ ∈ codiscrete (X := ℂ) :=
    (xi_analyticOnNhd F Set.univ).preimage_zero_mem_codiscrete (x := (1 : ℂ)) (xi_one_ne_zero F)
  have hdisc : IsDiscrete {s : ℂ | completedXi F s = 0} := by
    have hd := isDiscrete_of_codiscreteWithin (U := Set.univ)
      (s := {z : ℂ | completedXi F z = 0}) hc
    simpa using hd
  have hclosed : IsClosed {s : ℂ | completedXi F s = 0} :=
    isClosed_singleton.preimage (xi_differentiable F).continuous
  have hfin : (Metric.closedBall (1 : ℂ) R ∩ {s : ℂ | completedXi F s = 0}).Finite :=
    Metric.finite_isBounded_inter_isClosed hdisc Metric.isBounded_closedBall hclosed
  apply hfin.subset
  intro ρ hρ
  simp only [Function.mem_support, ne_eq, xiSignedMultiplicity] at hρ
  by_cases hz : completedXi F ρ = 0 ∧ dist ρ 1 ≤ R
  · exact ⟨Metric.mem_closedBall.mpr hz.2, hz.1⟩
  · simp [hz] at hρ

/-- Finite zero set of the actual completed xi function about `1`. -/
def xiZeroSet (R : ℝ) : Finset ℂ := (xiSignedMultiplicity_finite F R).toFinset

@[simp] theorem xiZeroSet_spec {R : ℝ} {ρ : ℂ} :
    ρ ∈ xiZeroSet F R ↔ completedXi F ρ = 0 ∧ dist ρ 1 ≤ R := by
  rw [xiZeroSet, Set.Finite.mem_toFinset]
  simp only [Function.mem_support, ne_eq, xiSignedMultiplicity]
  by_cases h : completedXi F ρ = 0 ∧ dist ρ 1 ≤ R
  · simp only [h, and_self, ↓reduceIte]
    have hzero : analyticOrderNatAt (completedXi F) ρ ≠ 0 := by
      simp only [analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero]
      have hne : analyticOrderAt (completedXi F) ρ ≠ 0 :=
        ((xi_differentiable F).analyticAt ρ).analyticOrderAt_ne_zero.mpr h.1
      simp [hne, completedXi_analyticOrderAt_ne_top F ρ]
    simp [hzero]
  · simp [h]

/-- Actual analytic multiplicity, with no artificial truncation. -/
def xiMultiplicity (ρ : ℂ) : ℕ := analyticOrderNatAt (completedXi F) ρ

private theorem even_analyticOrderNatAt_of_even {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f ≠ 0) (heven : ∀ z, f (-z) = f z) :
    Even (analyticOrderNatAt f 0) := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro htop
    apply hf0
    exact (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0
      (fun w ↦ hf.analyticAt w)).mp htop
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticAt 0).analyticOrderAt_ne_top.mp htop
  have hfgneg : (fun z ↦ f (-z)) =ᶠ[𝓝 0]
      (fun z ↦ ((-z) - 0) ^ analyticOrderNatAt f 0 • g (-z)) :=
    hfg.comp_tendsto (by simpa using (continuous_neg.tendsto (0 : ℂ)))
  have hpunct : (fun z ↦ g z) =ᶠ[𝓝[≠] 0]
      (fun z ↦ (-1 : ℂ) ^ analyticOrderNatAt f 0 * g (-z)) := by
    filter_upwards [hfg.filter_mono nhdsWithin_le_nhds,
      hfgneg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzn hz0
    simp only [sub_zero, smul_eq_mul] at hz hzn
    have hzne : z ≠ 0 := by simpa using hz0
    apply mul_left_cancel₀ (pow_ne_zero (analyticOrderNatAt f 0) hzne)
    calc
      z ^ analyticOrderNatAt f 0 * g z = f z := hz.symm
      _ = f (-z) := (heven z).symm
      _ = (-z) ^ analyticOrderNatAt f 0 * g (-z) := hzn
      _ = z ^ analyticOrderNatAt f 0 *
          ((-1 : ℂ) ^ analyticOrderNatAt f 0 * g (-z)) := by rw [neg_pow]; ring
  have hnhds : (fun z ↦ g z) =ᶠ[𝓝 0]
      (fun z ↦ (-1 : ℂ) ^ analyticOrderNatAt f 0 * g (-z)) := by
    exact (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hg.continuousAt (by fun_prop)).mp hpunct
  have h0 := hnhds.self_of_nhds
  simp only [neg_zero] at h0
  have hsign : (-1 : ℂ) ^ analyticOrderNatAt f 0 = 1 := by
    apply mul_left_cancel₀ hg0
    simpa [mul_comm] using h0.symm
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp hsign

private theorem xiMultiplicity_half_even :
    Even (xiMultiplicity F (1 / 2)) := by
  have hf0 : centeredXi F ≠ 0 := by
    intro h
    have hz := congrFun h (1 / 2 : ℂ)
    exact centeredXi_one_half_ne_zero F (by simpa using hz)
  have he := even_analyticOrderNatAt_of_even (centeredXi_differentiable F) hf0
    (centeredXi_neg F)
  have ho : analyticOrderAt (centeredXi F) 0 =
      analyticOrderAt (completedXi F) (1 / 2) := by
    have h := analyticOrderAt_comp_of_deriv_ne_zero
      (f := completedXi F) (g := fun z : ℂ ↦ (1 / 2 : ℂ) + z) (z₀ := 0)
      (by fun_prop) (by simp)
    change analyticOrderAt (centeredXi F) 0 =
      analyticOrderAt (completedXi F) ((1 / 2 : ℂ) + 0) at h
    simpa only [add_zero] using h
  change Even (analyticOrderAt (completedXi F) (1 / 2)).toNat
  rw [← ho]
  exact he

private theorem xiMultiplicity_reflection (ρ : ℂ) :
    xiMultiplicity F (1 - ρ) = xiMultiplicity F ρ := by
  have hfun : completedXi F ∘ (fun z : ℂ ↦ 1 - z) = completedXi F := by
    funext z
    exact (xi_reflection F z).symm
  have ho := analyticOrderAt_comp_of_deriv_ne_zero
    (f := completedXi F) (g := fun z : ℂ ↦ 1 - z) (z₀ := ρ)
    (by fun_prop) (by simp)
  rw [hfun] at ho
  change (analyticOrderAt (completedXi F) (1 - ρ)).toNat =
    (analyticOrderAt (completedXi F) ρ).toNat
  exact congrArg ENat.toNat ho.symm

private theorem xi_zero_re_eq_half (hERH : CompletedXiERH F) {ρ : ℂ}
    (hρ : completedXi F ρ = 0) : ρ.re = 1 / 2 := by
  have hz : centeredXi F (ρ - 1 / 2) = 0 := by
    change completedXi F ((1 / 2 : ℂ) + (ρ - 1 / 2)) = 0
    have harg : (1 / 2 : ℂ) + (ρ - 1 / 2) = ρ := by ring
    rw [harg]
    exact hρ
  have hr := centeredXi_zero_re_eq_zero F hERH hz
  have hr' : ρ.re - 1 / 2 = 0 := by simpa using hr
  linarith

private theorem dist_one_sub_one_eq_of_zero (hERH : CompletedXiERH F) {ρ : ℂ}
    (hρ : completedXi F ρ = 0) : dist (1 - ρ) 1 = dist ρ 1 := by
  have hre := xi_zero_re_eq_half F hERH hρ
  rw [dist_eq_norm, dist_eq_norm]
  have hsquare : ‖(1 - ρ) - 1‖ ^ 2 = ‖ρ - 1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hre]
    ring
  nlinarith [norm_nonneg ((1 - ρ) - 1), norm_nonneg (ρ - 1)]

private theorem xiZeroSet_reflect_mem (hERH : CompletedXiERH F) {R : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ xiZeroSet F R) : 1 - ρ ∈ xiZeroSet F R := by
  rw [xiZeroSet_spec] at hρ ⊢
  refine ⟨?_, ?_⟩
  · rw [← xi_reflection F ρ]
    exact hρ.1
  · rw [dist_one_sub_one_eq_of_zero F hERH hρ.1]
    exact hρ.2

private theorem xiMultiplicity_sum_even (hERH : CompletedXiERH F) (R : ℝ) :
    Even (∑ ρ ∈ xiZeroSet F R, xiMultiplicity F ρ) := by
  classical
  have hsum : (∑ ρ ∈ xiZeroSet F R, (xiMultiplicity F ρ : ZMod 2)) = 0 := by
    apply Finset.sum_involution (s := xiZeroSet F R)
      (f := fun ρ ↦ (xiMultiplicity F ρ : ZMod 2)) (fun ρ _ ↦ 1 - ρ)
    · intro a ha
      rw [xiMultiplicity_reflection]
      have htwo : (2 : ZMod 2) = 0 := by decide
      calc
        (xiMultiplicity F a : ZMod 2) + (xiMultiplicity F a : ZMod 2) =
            2 * (xiMultiplicity F a : ZMod 2) := by ring
        _ = 0 := by rw [htwo]; ring
    · intro a ha hne hfix
      change 1 - a = a at hfix
      have hre : a.re = 1 / 2 := by
        have h := congrArg Complex.re hfix
        simp only [Complex.sub_re, Complex.one_re] at h
        linarith
      have him : a.im = 0 := by
        have h := congrArg Complex.im hfix
        simp only [Complex.sub_im, Complex.one_im, zero_sub] at h
        linarith
      have ha0 : a = 1 / 2 := by
        apply Complex.ext
        · simpa using hre
        · simpa using him
      subst a
      exact hne (ZMod.natCast_eq_zero_iff_even.mpr (xiMultiplicity_half_even F))
    · intro a ha
      exact xiZeroSet_reflect_mem F hERH ha
    · intro a ha
      ring
  rw [← Nat.cast_sum] at hsum
  exact ZMod.natCast_eq_zero_iff_even.mp hsum

/-- The reciprocal factor in the naive (away-from-zeros) formula. -/
def zeroDivisorFactor (ρ s : ℂ) : ℂ :=
  ((1 - ρ) / (s - ρ)) ^ xiMultiplicity F ρ

/-- The factorized rational function with precisely the truncated zero divisor. -/
def xiFactorizedRational (R : ℝ) : ℂ → ℂ :=
  ∏ᶠ ρ, (· - ρ) ^ xiSignedMultiplicity F R ρ

private def xiRawQuotient (R : ℝ) : ℂ → ℂ :=
  (xiFactorizedRational F R)⁻¹ • completedXi F

private theorem xiSignedMultiplicity_eq_of_ne_zero {R : ℝ} {ρ : ℂ}
    (hρ : completedXi F ρ ≠ 0) : xiSignedMultiplicity F R ρ = 0 := by
  simp [xiSignedMultiplicity, hρ]

private theorem xiFactorizedRational_meromorphicAt (R : ℝ) (s : ℂ) :
    MeromorphicAt (xiFactorizedRational F R) s :=
  (Function.FactorizedRational.meromorphicNFOn_univ _ (Set.mem_univ s)).meromorphicAt

private theorem xiRawQuotient_meromorphicAt (R : ℝ) (s : ℂ) :
    MeromorphicAt (xiRawQuotient F R) s :=
  (xiFactorizedRational_meromorphicAt F R s).inv.smul
    (xi_analyticOnNhd F Set.univ s (Set.mem_univ s)).meromorphicAt

private theorem xiRawQuotient_meromorphicOn (R : ℝ) :
    MeromorphicOn (xiRawQuotient F R) Set.univ :=
  fun s _ ↦ xiRawQuotient_meromorphicAt F R s

private theorem meromorphicOrderAt_xiRawQuotient_nonneg (R : ℝ) (s : ℂ) :
    0 ≤ meromorphicOrderAt (xiRawQuotient F R) s := by
  rw [xiRawQuotient, meromorphicOrderAt_smul
    (xiFactorizedRational_meromorphicAt F R s).inv
    (xi_analyticOnNhd F Set.univ s (Set.mem_univ s)).meromorphicAt,
    meromorphicOrderAt_inv,
    xiFactorizedRational,
    Function.FactorizedRational.meromorphicOrderAt_eq _ (xiSignedMultiplicity_finite F R),
    ((xi_differentiable F).analyticAt s).meromorphicOrderAt_eq]
  by_cases hs : completedXi F s = 0 ∧ dist s 1 ≤ R
  · have hne : analyticOrderAt (completedXi F) s ≠ ⊤ :=
      completedXi_analyticOrderAt_ne_top F s
    lift analyticOrderAt (completedXi F) s to ℕ using hne with n hn
    have hsigned : xiSignedMultiplicity F R s = n := by
      simp [xiSignedMultiplicity, hs, analyticOrderNatAt, ← hn]
    rw [hsigned]
    simp
  · simp [xiSignedMultiplicity, hs]

/-- Entire normal-form quotient after removing the truncated zero divisor. -/
def truncatedXi (R : ℝ) : ℂ → ℂ :=
  (xiFactorizedRational F R 1 / completedXi F 1) •
    toMeromorphicNFOn (xiRawQuotient F R) Set.univ

private theorem meromorphicOrderAt_xiRawQuotient_eq_zero (R : ℝ) {s : ℂ}
    (hs : dist s 1 ≤ R) : meromorphicOrderAt (xiRawQuotient F R) s = 0 := by
  rw [xiRawQuotient, meromorphicOrderAt_smul
    (xiFactorizedRational_meromorphicAt F R s).inv
    (xi_analyticOnNhd F Set.univ s (Set.mem_univ s)).meromorphicAt,
    meromorphicOrderAt_inv, xiFactorizedRational,
    Function.FactorizedRational.meromorphicOrderAt_eq _ (xiSignedMultiplicity_finite F R),
    ((xi_differentiable F).analyticAt s).meromorphicOrderAt_eq]
  by_cases hz : completedXi F s = 0
  · have hne : analyticOrderAt (completedXi F) s ≠ ⊤ :=
      completedXi_analyticOrderAt_ne_top F s
    lift analyticOrderAt (completedXi F) s to ℕ using hne with n hn
    have hsigned : xiSignedMultiplicity F R s = n := by
      simp [xiSignedMultiplicity, hz, hs, analyticOrderNatAt, ← hn]
    rw [hsigned]
    simp
  · have ho : analyticOrderAt (completedXi F) s = 0 :=
      ((xi_differentiable F).analyticAt s).analyticOrderAt_eq_zero.mpr hz
    simp [xiSignedMultiplicity, hz, ho]

private theorem xiFactorizedRational_one_ne_zero (R : ℝ) :
    xiFactorizedRational F R 1 ≠ 0 := by
  apply Function.FactorizedRational.ne_zero
  exact xiSignedMultiplicity_eq_of_ne_zero F (xi_one_ne_zero F)

private theorem xiRawQuotientNF_analyticOnNhd (R : ℝ) :
    AnalyticOnNhd ℂ (toMeromorphicNFOn (xiRawQuotient F R) Set.univ) Set.univ := by
  intro s _
  rw [← (meromorphicNFOn_toMeromorphicNFOn (xiRawQuotient F R) Set.univ
    (Set.mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt,
    meromorphicOrderAt_toMeromorphicNFOn (xiRawQuotient_meromorphicOn F R) (Set.mem_univ s)]
  exact meromorphicOrderAt_xiRawQuotient_nonneg F R s

/-- The normalized truncation has no zero in the open ball about `1`. -/
theorem truncatedXi_ne_zero (R : ℝ) {s : ℂ} (hs : dist s 1 < R) :
    truncatedXi F R s ≠ 0 := by
  have horder : meromorphicOrderAt
      (toMeromorphicNFOn (xiRawQuotient F R) Set.univ) s = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn (xiRawQuotient_meromorphicOn F R)
      (Set.mem_univ s)]
    exact meromorphicOrderAt_xiRawQuotient_eq_zero F R (le_of_lt hs)
  have ha := xiRawQuotientNF_analyticOnNhd F R s (Set.mem_univ s)
  rw [ha.meromorphicOrderAt_eq] at horder
  have hzero : analyticOrderAt (toMeromorphicNFOn (xiRawQuotient F R) Set.univ) s = 0 := by
    simpa using horder
  have hnf : toMeromorphicNFOn (xiRawQuotient F R) Set.univ s ≠ 0 :=
    ha.analyticOrderAt_eq_zero.mp hzero
  exact mul_ne_zero (div_ne_zero (xiFactorizedRational_one_ne_zero F R) (xi_one_ne_zero F)) hnf

/-- The regularized quotient is genuinely entire. -/
theorem truncatedXi_differentiable (R : ℝ) : Differentiable ℂ (truncatedXi F R) := by
  exact (differentiableOn_univ.mp
    (xiRawQuotientNF_analyticOnNhd F R).differentiableOn).const_smul _

private theorem xiRawQuotient_apply_of_notMem {R : ℝ} {s : ℂ}
    (_hs : s ∉ xiZeroSet F R) :
    xiRawQuotient F R s = completedXi F s / xiFactorizedRational F R s := by
  change (xiFactorizedRational F R s)⁻¹ * completedXi F s = _
  rw [div_eq_mul_inv, mul_comm]

private theorem xiRawQuotientNF_apply_of_notMem {R : ℝ} {s : ℂ}
    (hs : s ∉ xiZeroSet F R) :
    toMeromorphicNFOn (xiRawQuotient F R) Set.univ s = xiRawQuotient F R s := by
  have hd : xiSignedMultiplicity F R s = 0 := by
    have hs' : ¬(completedXi F s = 0 ∧ dist s 1 ≤ R) := by simpa using hs
    by_cases hz : completedXi F s = 0
    · have hR : ¬dist s 1 ≤ R := fun hR ↦ hs' ⟨hz, hR⟩
      simp [xiSignedMultiplicity, hz, hR]
    · exact xiSignedMultiplicity_eq_of_ne_zero F hz
  have hfactor : AnalyticAt ℂ (xiFactorizedRational F R) s :=
    Function.FactorizedRational.analyticAt (le_of_eq hd.symm)
  have hne : xiFactorizedRational F R s ≠ 0 :=
    Function.FactorizedRational.ne_zero hd
  have ha : AnalyticAt ℂ (xiRawQuotient F R) s :=
    (hfactor.inv hne).smul ((xi_differentiable F).analyticAt s)
  simp [toMeromorphicNFOn, xiRawQuotient_meromorphicOn F R,
    toMeromorphicNFAt_eq_self.2 ha.meromorphicNFAt]

private theorem xiSignedMultiplicity_eq_xiMultiplicity_of_mem {R : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ xiZeroSet F R) :
    xiSignedMultiplicity F R ρ = (xiMultiplicity F ρ : ℤ) := by
  have h := xiZeroSet_spec F |>.mp hρ
  simp [xiSignedMultiplicity, xiMultiplicity, h.1, h.2]

private theorem xiFactorizedRational_apply (R : ℝ) (s : ℂ) :
    xiFactorizedRational F R s =
      ∏ ρ ∈ xiZeroSet F R, (s - ρ) ^ xiMultiplicity F ρ := by
  classical
  have hsub : (fun ρ ↦ (s - ρ) ^ xiSignedMultiplicity F R ρ).mulSupport ⊆
      xiZeroSet F R := by
    intro ρ hρ
    change ρ ∈ (xiSignedMultiplicity_finite F R).toFinset
    rw [Set.Finite.mem_toFinset]
    intro hd
    apply hρ
    simp [hd]
  calc
    xiFactorizedRational F R s = ∏ᶠ ρ, (s - ρ) ^ xiSignedMultiplicity F R ρ := by
      rw [xiFactorizedRational, Function.FactorizedRational.finprod_eq_fun
        (xiSignedMultiplicity_finite F R)]
    _ = ∏ ρ ∈ xiZeroSet F R, (s - ρ) ^ xiSignedMultiplicity F R ρ :=
      finprod_eq_prod_of_mulSupport_subset _ hsub
    _ = ∏ ρ ∈ xiZeroSet F R, (s - ρ) ^ xiMultiplicity F ρ := by
      apply Finset.prod_congr rfl
      intro ρ hρ
      rw [xiSignedMultiplicity_eq_xiMultiplicity_of_mem F hρ, zpow_natCast]

/-- Away from the truncated zero set, the regularized function is exactly the
naive normalized product. -/
theorem truncatedXi_apply_of_notMem {R : ℝ} {s : ℂ} (hs : s ∉ xiZeroSet F R) :
    truncatedXi F R s = completedXi F s / completedXi F 1 *
      ∏ ρ ∈ xiZeroSet F R, zeroDivisorFactor F ρ s := by
  rw [truncatedXi]
  change (xiFactorizedRational F R 1 / completedXi F 1) *
    toMeromorphicNFOn (xiRawQuotient F R) Set.univ s = _
  rw [xiRawQuotientNF_apply_of_notMem F hs, xiRawQuotient_apply_of_notMem F hs,
    xiFactorizedRational_apply F R s, xiFactorizedRational_apply F R 1]
  have hprod :
      (∏ ρ ∈ xiZeroSet F R, ((1 : ℂ) - ρ) ^ xiMultiplicity F ρ) /
        (∏ ρ ∈ xiZeroSet F R, (s - ρ) ^ xiMultiplicity F ρ) =
      ∏ ρ ∈ xiZeroSet F R, zeroDivisorFactor F ρ s := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro ρ _
    rw [zeroDivisorFactor, div_pow]
  calc
    ((∏ ρ ∈ xiZeroSet F R, ((1 : ℂ) - ρ) ^ xiMultiplicity F ρ) / completedXi F 1) *
        (completedXi F s / ∏ ρ ∈ xiZeroSet F R, (s - ρ) ^ xiMultiplicity F ρ) =
      completedXi F s / completedXi F 1 *
        ((∏ ρ ∈ xiZeroSet F R, ((1 : ℂ) - ρ) ^ xiMultiplicity F ρ) /
          (∏ ρ ∈ xiZeroSet F R, (s - ρ) ^ xiMultiplicity F ρ)) := by ring
    _ = _ := by rw [hprod]

/-- Normalization at the center. -/
theorem truncatedXi_one (R : ℝ) : truncatedXi F R 1 = 1 := by
  have hs : (1 : ℂ) ∉ xiZeroSet F R := by
    intro h
    exact xi_one_ne_zero F ((xiZeroSet_spec F).mp h).1
  rw [truncatedXi_apply_of_notMem F hs]
  have hprod : (∏ ρ ∈ xiZeroSet F R, zeroDivisorFactor F ρ 1) = 1 := by
    apply Finset.prod_eq_one
    intro ρ hρ
    have hrho : ρ ≠ 1 := by
      intro h
      subst ρ
      exact xi_one_ne_zero F (xiZeroSet_spec F |>.mp hρ).1
    simp [zeroDivisorFactor, sub_ne_zero.mpr (Ne.symm hrho)]
  rw [hprod, div_self (xi_one_ne_zero F), one_mul]

/-- Norm form of the naive product, for maximum-modulus estimates. -/
theorem truncatedXi_norm_apply_of_notMem {R : ℝ} {s : ℂ} (hs : s ∉ xiZeroSet F R) :
    ‖truncatedXi F R s‖ = ‖completedXi F s‖ / ‖completedXi F 1‖ *
      ∏ ρ ∈ xiZeroSet F R, ‖zeroDivisorFactor F ρ s‖ := by
  rw [truncatedXi_apply_of_notMem F hs, norm_mul, norm_div, norm_prod]

private theorem xiFactorizedRational_eq_prod (R : ℝ) :
    xiFactorizedRational F R =
      ∏ ρ ∈ xiZeroSet F R, (· - ρ) ^ xiSignedMultiplicity F R ρ := by
  rw [xiFactorizedRational]
  apply finprod_eq_prod_of_mulSupport_subset
  rw [Function.FactorizedRational.mulSupport]
  intro ρ hρ
  change ρ ∈ (xiSignedMultiplicity_finite F R).toFinset
  simpa only [Set.Finite.mem_toFinset] using hρ

private theorem xiRawQuotient_eq_div (R : ℝ) :
    xiRawQuotient F R = fun s ↦ completedXi F s / xiFactorizedRational F R s := by
  funext s
  change (xiFactorizedRational F R s)⁻¹ * completedXi F s = _
  rw [div_eq_mul_inv, mul_comm]

private theorem logDeriv_xiFactorizedRational (R : ℝ) {s : ℂ}
    (hs : s ∉ xiZeroSet F R) :
    logDeriv (xiFactorizedRational F R) s =
      ∑ ρ ∈ xiZeroSet F R, (xiMultiplicity F ρ : ℂ) / (s - ρ) := by
  rw [xiFactorizedRational_eq_prod]
  have hne : ∀ ρ ∈ xiZeroSet F R,
      ((· - ρ) ^ xiSignedMultiplicity F R ρ) s ≠ 0 := by
    intro ρ hρ
    have hsr : s - ρ ≠ 0 := by
      intro h
      have : s = ρ := sub_eq_zero.mp h
      subst s
      exact hs hρ
    exact zpow_ne_zero _ hsr
  have hd : ∀ ρ ∈ xiZeroSet F R,
      DifferentiableAt ℂ ((· - ρ) ^ xiSignedMultiplicity F R ρ) s := by
    intro ρ hρ
    have hsr : s - ρ ≠ 0 := by
      intro h
      have hsr' : s = ρ := sub_eq_zero.mp h
      subst s
      exact hs hρ
    exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ z - ρ) s).zpow
      (Or.inl hsr)
  rw [logDeriv_prod hne hd]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hsr : s - ρ ≠ 0 := by
    intro h
    have : s = ρ := sub_eq_zero.mp h
    subst s
    exact hs hρ
  change logDeriv (fun z : ℂ ↦ (z - ρ) ^ xiSignedMultiplicity F R ρ) s = _
  rw [logDeriv_fun_zpow (by fun_prop) (xiSignedMultiplicity F R ρ),
    xiSignedMultiplicity_eq_xiMultiplicity_of_mem F hρ]
  have hbase : logDeriv (fun z : ℂ ↦ z - ρ) s = 1 / (s - ρ) := by
    simp [logDeriv_apply]
  rw [hbase]
  push_cast
  ring

/-- Logarithmic derivative of the finite truncation away from all zeros of xi. -/
theorem logDeriv_truncatedXi (R : ℝ) {s : ℂ} (hs : completedXi F s ≠ 0) :
    logDeriv (truncatedXi F R) s = logDeriv (completedXi F) s -
      ∑ ρ ∈ xiZeroSet F R, (xiMultiplicity F ρ : ℂ) / (s - ρ) := by
  have hsZ : s ∉ xiZeroSet F R := by
    intro h
    exact hs ((xiZeroSet_spec F).mp h).1
  have hd : xiSignedMultiplicity F R s = 0 :=
    xiSignedMultiplicity_eq_of_ne_zero F hs
  have hP : xiFactorizedRational F R s ≠ 0 :=
    Function.FactorizedRational.ne_zero hd
  have hPd : DifferentiableAt ℂ (xiFactorizedRational F R) s :=
    (Function.FactorizedRational.analyticAt (le_of_eq hd.symm)).differentiableAt
  have hc : xiFactorizedRational F R 1 / completedXi F 1 ≠ 0 :=
    div_ne_zero (xiFactorizedRational_one_ne_zero F R) (xi_one_ne_zero F)
  calc
    logDeriv (truncatedXi F R) s =
        logDeriv (toMeromorphicNFOn (xiRawQuotient F R) Set.univ) s := by
      exact logDeriv_const_mul s _ hc
    _ = logDeriv (xiRawQuotient F R) s := by
      have heq := (xiRawQuotient_meromorphicOn F R).toMeromorphicNFOn_eq_self_on_nhdsNE
        (Set.mem_univ s)
      have heqN : toMeromorphicNFOn (xiRawQuotient F R) Set.univ =ᶠ[𝓝 s]
          xiRawQuotient F R := eventuallyEq_nhds_of_eventuallyEq_nhdsNE heq
        (xiRawQuotientNF_apply_of_notMem F hsZ)
      rw [logDeriv_apply, logDeriv_apply, heqN.deriv_eq,
        xiRawQuotientNF_apply_of_notMem F hsZ]
    _ = logDeriv (completedXi F) s - logDeriv (xiFactorizedRational F R) s := by
      rw [xiRawQuotient_eq_div]
      exact logDeriv_div s hs hP (xi_differentiable F s) hPd
    _ = _ := by rw [logDeriv_xiFactorizedRational F R hsZ]

private theorem xiDenominatorProduct_reflection (hERH : CompletedXiERH F) (R : ℝ) (s : ℂ) :
    (∏ ρ ∈ xiZeroSet F R, ((1 - s) - ρ) ^ xiMultiplicity F ρ) =
      ∏ ρ ∈ xiZeroSet F R, (s - ρ) ^ xiMultiplicity F ρ := by
  classical
  have hinj : Set.InjOn (fun ρ : ℂ ↦ 1 - ρ) (xiZeroSet F R) := by
    intro a _ b _ h
    have hh := congrArg (fun z : ℂ ↦ 1 - z) h
    simpa using hh
  have himage : (xiZeroSet F R).image (fun ρ : ℂ ↦ 1 - ρ) = xiZeroSet F R := by
    ext b
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact xiZeroSet_reflect_mem F hERH ha
    · intro hb
      exact ⟨1 - b, xiZeroSet_reflect_mem F hERH hb, by ring⟩
  calc
    (∏ ρ ∈ xiZeroSet F R, ((1 - s) - ρ) ^ xiMultiplicity F ρ) =
        ∏ ρ ∈ (xiZeroSet F R).image (fun ρ : ℂ ↦ 1 - ρ),
          ((1 - s) - ρ) ^ xiMultiplicity F ρ := by rw [himage]
    _ = ∏ ρ ∈ xiZeroSet F R,
        ((1 - s) - (1 - ρ)) ^ xiMultiplicity F (1 - ρ) :=
      Finset.prod_image hinj
    _ = ∏ ρ ∈ xiZeroSet F R,
        (-1 : ℂ) ^ xiMultiplicity F ρ * (s - ρ) ^ xiMultiplicity F ρ := by
      apply Finset.prod_congr rfl
      intro ρ _
      rw [xiMultiplicity_reflection, show (1 - s) - (1 - ρ) = -(s - ρ) by ring, neg_pow]
    _ = (-1 : ℂ) ^ (∑ ρ ∈ xiZeroSet F R, xiMultiplicity F ρ) *
        ∏ ρ ∈ xiZeroSet F R, (s - ρ) ^ xiMultiplicity F ρ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ = _ := by rw [(xiMultiplicity_sum_even F hERH R).neg_one_pow, one_mul]

private theorem zeroDivisorProduct_eq (R : ℝ) (s : ℂ) :
    (∏ ρ ∈ xiZeroSet F R, zeroDivisorFactor F ρ s) =
      (∏ ρ ∈ xiZeroSet F R, ((1 : ℂ) - ρ) ^ xiMultiplicity F ρ) /
        ∏ ρ ∈ xiZeroSet F R, (s - ρ) ^ xiMultiplicity F ρ := by
  simp only [zeroDivisorFactor, div_pow]
  rw [← Finset.prod_div_distrib]

private theorem truncatedXi_reflection_of_re_gt_one (hERH : CompletedXiERH F)
    (R : ℝ) {s : ℂ} (hs : 1 < s.re) :
    truncatedXi F R (1 - s) = truncatedXi F R s := by
  have hxi : completedXi F s ≠ 0 := hERH (by linarith)
  have hsZ : s ∉ xiZeroSet F R := by
    intro h
    exact hxi ((xiZeroSet_spec F).mp h).1
  have hxiRef : completedXi F (1 - s) ≠ 0 := by
    rw [← xi_reflection F s]
    exact hxi
  have hsRefZ : 1 - s ∉ xiZeroSet F R := by
    intro h
    exact hxiRef ((xiZeroSet_spec F).mp h).1
  rw [truncatedXi_apply_of_notMem F hsRefZ, truncatedXi_apply_of_notMem F hsZ,
    zeroDivisorProduct_eq, zeroDivisorProduct_eq, ← xi_reflection F s,
    xiDenominatorProduct_reflection F hERH R s]

/-- Under ERH, the finite center-at-one truncation satisfies the functional equation. -/
theorem truncatedXi_reflection (hERH : CompletedXiERH F) (R : ℝ) (s : ℂ) :
    truncatedXi F R (1 - s) = truncatedXi F R s := by
  have hd : Differentiable ℂ (fun s : ℂ ↦ truncatedXi F R (1 - s)) := by
    intro s
    exact (truncatedXi_differentiable F R (1 - s)).comp s
      ((differentiable_const (1 : ℂ)).sub differentiable_id).differentiableAt
  have hfun : (fun s : ℂ ↦ truncatedXi F R (1 - s)) = truncatedXi F R := by
    apply AnalyticOnNhd.eq_of_eventuallyEq
      (hd.differentiableOn.analyticOnNhd isOpen_univ)
      ((truncatedXi_differentiable F R).differentiableOn.analyticOnNhd isOpen_univ)
      (z₀ := (2 : ℂ))
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {s : ℂ | 1 < s.re})] with s hs
    exact truncatedXi_reflection_of_re_gt_one F hERH R hs
  exact congrFun hfun s

/-- The derivative at the symmetry center vanishes. -/
theorem truncatedXi_deriv_half (hERH : CompletedXiERH F) (R : ℝ) :
    deriv (truncatedXi F R) (1 / 2) = 0 := by
  have hfun : (fun s : ℂ ↦ truncatedXi F R (1 - s)) = truncatedXi F R :=
    funext (truncatedXi_reflection F hERH R)
  have hd := congrFun (congrArg deriv hfun) (1 / 2 : ℂ)
  rw [deriv_comp_const_sub] at hd
  have hhalf : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
  rw [hhalf] at hd
  exact CharZero.neg_eq_self_iff.mp hd

/-- The truncation is nonzero at the symmetry center whenever the open ball contains it. -/
theorem truncatedXi_half_ne_zero (R : ℝ) (hR : (1 / 2 : ℝ) < R) :
    truncatedXi F R (1 / 2) ≠ 0 := by
  apply truncatedXi_ne_zero F R
  have hdist : dist (1 / 2 : ℂ) 1 = 1 / 2 := by
    norm_num [dist_eq_norm, Complex.norm_def, Complex.normSq]
  rw [hdist]
  exact hR

/-- Logarithmic-derivative form of the central derivative identity. -/
theorem logDeriv_truncatedXi_half (hERH : CompletedXiERH F) (R : ℝ) :
    logDeriv (truncatedXi F R) (1 / 2) = 0 := by
  rw [logDeriv_apply, truncatedXi_deriv_half F hERH R, zero_div]

#print sig xiSignedMultiplicity
#print sig xiSignedMultiplicity_finite
#print sig xiZeroSet
#print sig xiZeroSet_spec
#print sig xiMultiplicity
#print sig zeroDivisorFactor
#print sig xiFactorizedRational
#print sig truncatedXi
#print sig truncatedXi_ne_zero
#print sig truncatedXi_differentiable
#print sig truncatedXi_apply_of_notMem
#print sig truncatedXi_one
#print sig truncatedXi_norm_apply_of_notMem
#print sig logDeriv_truncatedXi
#print sig truncatedXi_reflection
#print sig truncatedXi_deriv_half
#print sig truncatedXi_half_ne_zero
#print sig logDeriv_truncatedXi_half

assert_axioms_only xiSignedMultiplicity xiSignedMultiplicity_finite xiZeroSet xiZeroSet_spec
  xiMultiplicity zeroDivisorFactor xiFactorizedRational truncatedXi truncatedXi_ne_zero
  truncatedXi_differentiable truncatedXi_apply_of_notMem truncatedXi_one
  truncatedXi_norm_apply_of_notMem logDeriv_truncatedXi truncatedXi_reflection
  truncatedXi_deriv_half truncatedXi_half_ne_zero logDeriv_truncatedXi_half

end Elkies28.RouteE
