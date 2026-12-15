import RouteE.DirichletBridge

/-!
# Real Dirichlet series for arbitrary ray-class characters

This file removes the reality assumption from the ray-character Dirichlet
series used in `DirichletBridge`.  It also treats finite products whose
characters may have different moduli, and the averaged coefficient
`Λ_K - c * ∑ χ, Re Λ_χ`.
-/

noncomputable section

set_option maxHeartbeats 800000

open Set Filter NumberField
open scoped NumberField BigOperators Topology

namespace Elkies28.RouteE

open Complex

/-- Real part of the von Mangoldt coefficients of an arbitrary ray character. -/
def rayReCoeff (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m) (n : ℕ) : ℝ :=
  (New.vonMangoldtRay K χ n).re

/-- The new coefficient is definitionally the older real-ray coefficient. -/
theorem rayReCoeff_eq_rayRealCoeff (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m) (n : ℕ) :
    rayReCoeff K χ n = rayRealCoeff K χ n := rfl

/-- The real part of a complex `LSeries` term is the corresponding real
`dirichletTerm`, without any reality assumption on the character. -/
theorem LSeries_term_re_eq_dirichletTerm_rayReCoeff
    (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (σ : ℝ) (n : ℕ) :
    (LSeries.term (New.vonMangoldtRay K χ) (σ : ℂ) n).re =
      dirichletTerm (rayReCoeff K χ) σ n := by
  by_cases hn : n = 0
  · subst n
    simp [dirichletTerm, rayReCoeff, New.vonMangoldtRay]
  · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [show -(σ : ℂ) = ((-σ : ℝ) : ℂ) by simp,
      show (n : ℂ) = (((n : ℝ) : ℂ)) by norm_cast,
      ← Complex.ofReal_cpow hnpos.le (-σ)]
    simp [dirichletTerm, rayReCoeff]

/-- Hreal-free real-part form of the nonprincipal ray-character expansion. -/
theorem hasSum_dirichletTerm_rayReCoeff (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) (hnon : ¬χ.IsPrincipal)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    HasSum (dirichletTerm (rayReCoeff K χ) σ)
      (-logDeriv (New.entireRayHeckeL K χ) (σ : ℂ)).re := by
  have h := (isEntire_entireRayHeckeL K χ hm).LSeriesHasSum_vonMangoldtRay
    hnorm (s := (σ : ℂ)) (by simpa using hσ)
  simp only [if_neg hnon, zero_div, zero_sub] at h
  rw [LSeriesHasSum] at h
  exact (Complex.hasSum_re h).congr_fun
    (fun n => (LSeries_term_re_eq_dirichletTerm_rayReCoeff K χ σ n).symm)

/-- Summability of the real ray-character Dirichlet series, with no reality
assumption on the character. -/
theorem summable_dirichletTerm_rayReCoeff (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) (hnon : ¬χ.IsPrincipal)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (dirichletTerm (rayReCoeff K χ) σ) :=
  (hasSum_dirichletTerm_rayReCoeff K χ hm hnon hnorm hσ).summable

/-- The real ray sum is the real part of the negative Hecke logarithmic
derivative. -/
theorem rayRealQ_eq_re_logDeriv (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) (hnon : ¬χ.IsPrincipal)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    (dirichletQ (rayReCoeff K χ) σ : ℂ) =
      (((-logDeriv (New.entireRayHeckeL K χ) (σ : ℂ)).re : ℝ) : ℂ) := by
  simpa only [dirichletQ] using congrArg (fun r : ℝ => (r : ℂ))
    (hasSum_dirichletTerm_rayReCoeff K χ hm hnon hnorm hσ).tsum_eq

/-- Real-valued form of `rayRealQ_eq_re_logDeriv`. -/
theorem dirichletQ_rayReCoeff_eq_re_logDeriv (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hm : m ≠ ⊥) (hnon : ¬χ.IsPrincipal)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    dirichletQ (rayReCoeff K χ) σ =
      (-logDeriv (New.entireRayHeckeL K χ) (σ : ℂ)).re :=
  Complex.ofReal_injective (rayRealQ_eq_re_logDeriv K χ hm hnon hnorm hσ)

/-- Absolute value bound for the real ray coefficients. -/
theorem rayReCoeff_abs_le (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) (n : ℕ) :
    |rayReCoeff K χ n| ≤ New.vonMangoldtK K n := by
  exact (Complex.abs_re_le_norm _).trans
    (New.norm_vonMangoldtRay_le K (fun v => hnorm v.asIdeal) n)

/-- One-sided bound for the real ray coefficients. -/
theorem rayReCoeff_le_vonMangoldtK (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hnorm : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) (n : ℕ) :
    rayReCoeff K χ n ≤ New.vonMangoldtK K n := by
  exact (Complex.re_le_norm _).trans
    (New.norm_vonMangoldtRay_le K (fun v => hnorm v.asIdeal) n)

/-- At an index where the complex ray coefficient equals the cast field
coefficient, its real part is the field coefficient. -/
theorem rayReCoeff_eq_of_vonMangoldt_eq (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hreal : ∀ n : ℕ,
      New.vonMangoldtRay K χ n = (New.vonMangoldtK K n : ℂ)) (n : ℕ) :
    rayReCoeff K χ n = New.vonMangoldtK K n := by
  simp [rayReCoeff, hreal n]

/-- Finite-product factorization with a dependent family of ray moduli. -/
theorem fieldQ_eq_add_rayRealQ_of_factorization_finset
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    {ι : Type} {m : ι → Ideal (𝓞 K)}
    (χ : ∀ i, DedekindZetaZeroFree.RayClassCharacter K (m i)) (s : Finset ι)
    (hm : ∀ i ∈ s, m i ≠ ⊥) (hnon : ∀ i ∈ s, ¬(χ i).IsPrincipal)
    (hnorm : ∀ i ∈ s, ∀ I : Ideal (𝓞 K), ‖χ i I‖ ≤ 1)
    (hfactor : ∀ z : ℂ, 1 < z.re → dedekindP H z =
      dedekindP K z * ∏ i ∈ s, New.entireRayHeckeL K (χ i) z)
    {σ : ℝ} (hσ : 1 < σ) :
    fieldQ H σ = fieldQ K σ + ∑ i ∈ s, dirichletQ (rayReCoeff K (χ i)) σ := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  have hPK : dedekindP K (σ : ℂ) ≠ 0 := dedekindP_ne_zero K hσc
  have hLne : ∀ i ∈ s, New.entireRayHeckeL K (χ i) (σ : ℂ) ≠ 0 := by
    intro i hi
    exact New.entireRayHeckeL_ne_zero_of_re_gt K (hm i hi) (χ i) (by linarith)
  have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 (σ : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσc
  have hev : dedekindP H =ᶠ[𝓝 (σ : ℂ)]
      (fun z => dedekindP K z * ∏ i ∈ s, New.entireRayHeckeL K (χ i) z) := by
    filter_upwards [hopen] with z hz
    exact hfactor z hz
  have hlogH : logDeriv (dedekindP H) (σ : ℂ) =
      logDeriv (fun z => dedekindP K z *
        ∏ i ∈ s, New.entireRayHeckeL K (χ i) z) (σ : ℂ) := by
    simp only [logDeriv_apply]
    rw [hev.deriv_eq, hev.eq_of_nhds]
  have hlogprod : logDeriv
      (fun z => ∏ i ∈ s, New.entireRayHeckeL K (χ i) z) (σ : ℂ) =
      ∑ i ∈ s, logDeriv (New.entireRayHeckeL K (χ i)) (σ : ℂ) := by
    rw [show (fun z => ∏ i ∈ s, New.entireRayHeckeL K (χ i) z) =
      ∏ i ∈ s, New.entireRayHeckeL K (χ i) from
        funext (fun z => (Finset.prod_apply z s _).symm)]
    exact logDeriv_prod hLne
      (fun i _ => New.differentiable_entireRayHeckeL K (χ i) (σ : ℂ))
  have hlog : logDeriv (dedekindP H) (σ : ℂ) =
      logDeriv (dedekindP K) (σ : ℂ) +
        ∑ i ∈ s, logDeriv (New.entireRayHeckeL K (χ i)) (σ : ℂ) := by
    rw [hlogH, show (fun z => dedekindP K z *
        ∏ i ∈ s, New.entireRayHeckeL K (χ i) z) =
      (dedekindP K) * (fun z => ∏ i ∈ s, New.entireRayHeckeL K (χ i) z) from rfl]
    rw [logDeriv_mul (f := dedekindP K)
      (g := fun z => ∏ i ∈ s, New.entireRayHeckeL K (χ i) z)
      (σ : ℂ) hPK (Finset.prod_ne_zero_iff.mpr hLne)
      (differentiable_dedekindP K (σ : ℂ))
      (DifferentiableAt.fun_finsetProd (u := s) (fun i _ =>
        New.differentiable_entireRayHeckeL K (χ i) (σ : ℂ))), hlogprod]
  have hqH := congrArg Complex.re (fieldQ_eq_dedekind_logDeriv H hσ)
  have hqK := congrArg Complex.re (fieldQ_eq_dedekind_logDeriv K hσ)
  simp only [Complex.ofReal_re, Complex.sub_re] at hqH hqK
  have hlogre := congrArg Complex.re hlog
  simp only [Complex.add_re, Complex.re_sum] at hlogre
  have hsum : (∑ i ∈ s, dirichletQ (rayReCoeff K (χ i)) σ) =
      -∑ i ∈ s, (logDeriv (New.entireRayHeckeL K (χ i)) (σ : ℂ)).re := by
    calc
      _ = ∑ i ∈ s, (-logDeriv (New.entireRayHeckeL K (χ i)) (σ : ℂ)).re := by
        apply Finset.sum_congr rfl
        intro i hi
        exact dirichletQ_rayReCoeff_eq_re_logDeriv K (χ i) (hm i hi)
          (hnon i hi) (hnorm i hi) hσ
      _ = _ := by simp only [Complex.neg_re, Finset.sum_neg_distrib]
  rw [hsum]
  linarith

/-- Finite-type version of the dependent-modulus product factorization. -/
theorem fieldQ_eq_add_rayRealQ_of_factorization_prod
    (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H]
    {ι : Type} [Fintype ι] {m : ι → Ideal (𝓞 K)}
    (χ : ∀ i, DedekindZetaZeroFree.RayClassCharacter K (m i))
    (hm : ∀ i, m i ≠ ⊥) (hnon : ∀ i, ¬(χ i).IsPrincipal)
    (hnorm : ∀ i, ∀ I : Ideal (𝓞 K), ‖χ i I‖ ≤ 1)
    (hfactor : ∀ z : ℂ, 1 < z.re → dedekindP H z =
      dedekindP K z * ∏ i, New.entireRayHeckeL K (χ i) z)
    {σ : ℝ} (hσ : 1 < σ) :
    fieldQ H σ = fieldQ K σ + ∑ i, dirichletQ (rayReCoeff K (χ i)) σ := by
  simpa only using
    fieldQ_eq_add_rayRealQ_of_factorization_finset K H χ Finset.univ
      (fun i _ => hm i) (fun i _ => hnon i) (fun i _ => hnorm i)
      (fun z hz => by simpa only using hfactor z hz) hσ

/-- Summability of a finite sum of real ray-coefficient Dirichlet terms. -/
theorem summable_dirichletTerm_sum_rayReCoeff
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι]
    {m : ι → Ideal (𝓞 K)}
    (χ : ∀ i, DedekindZetaZeroFree.RayClassCharacter K (m i))
    {σ : ℝ} (hsum : ∀ i, Summable (dirichletTerm (rayReCoeff K (χ i)) σ)) :
    Summable (dirichletTerm (fun n => ∑ i, rayReCoeff K (χ i) n) σ) := by
  have h := summable_sum (s := Finset.univ) (fun i _ => hsum i)
  apply h.congr
  intro n
  simp only [dirichletTerm, Finset.sum_mul]

/-- The Dirichlet series of a finite coefficient sum is the sum of the
individual Dirichlet series. -/
theorem dirichletQ_sum_rayReCoeff
    (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι]
    {m : ι → Ideal (𝓞 K)}
    (χ : ∀ i, DedekindZetaZeroFree.RayClassCharacter K (m i))
    {σ : ℝ} (hsum : ∀ i, Summable (dirichletTerm (rayReCoeff K (χ i)) σ)) :
    dirichletQ (fun n => ∑ i, rayReCoeff K (χ i) n) σ =
      ∑ i, dirichletQ (rayReCoeff K (χ i)) σ := by
  unfold dirichletQ
  rw [← Summable.tsum_finsetSum (fun i _ => hsum i)]
  apply tsum_congr
  intro n
  simp only [dirichletTerm, Finset.sum_mul]

/-- Averaged coefficient `Λ_K - c * ∑χ Re Λ_χ`. -/
def combinedCoeff (K : Type) [Field K] [NumberField K] (c : ℝ)
    {ι : Type} [Fintype ι] {m : ι → Ideal (𝓞 K)}
    (χ : ∀ i, DedekindZetaZeroFree.RayClassCharacter K (m i)) (n : ℕ) : ℝ :=
  New.vonMangoldtK K n - c * ∑ i, (New.vonMangoldtRay K (χ i) n).re

/-- Exact Dirichlet-series identity for the averaged coefficient. -/
theorem dirichletQ_combinedCoeff
    (K : Type) [Field K] [NumberField K] (c : ℝ)
    {ι : Type} [Fintype ι] {m : ι → Ideal (𝓞 K)}
    (χ : ∀ i, DedekindZetaZeroFree.RayClassCharacter K (m i))
    {σ : ℝ} (hsum : ∀ i, Summable (dirichletTerm (rayReCoeff K (χ i)) σ))
    (hK : Summable (dirichletTerm (New.vonMangoldtK K) σ)) :
    dirichletQ (combinedCoeff K c χ) σ =
      fieldQ K σ - c * ∑ i, dirichletQ (rayReCoeff K (χ i)) σ := by
  have hS := summable_dirichletTerm_sum_rayReCoeff K χ hsum
  have hcS : Summable (dirichletTerm
      (fun n => c * ∑ i, rayReCoeff K (χ i) n) σ) := by
    apply (hS.mul_left c).congr
    intro n
    unfold dirichletTerm
    ring
  have hdiff : dirichletQ (combinedCoeff K c χ) σ =
      fieldQ K σ - dirichletQ (fun n => c * ∑ i, rayReCoeff K (χ i) n) σ := by
    unfold fieldQ dirichletQ
    rw [← hK.tsum_sub hcS]
    apply tsum_congr
    intro n
    simp only [combinedCoeff, rayReCoeff, dirichletTerm]
    ring
  rw [hdiff, dirichletQ_const_mul, dirichletQ_sum_rayReCoeff K χ hsum]

/-- The normalizing weight is one when `c = 1/(d-1)` and the family has
`d-1` members. -/
theorem combinedCoeff_weight_eq_one
    {ι : Type} [Fintype ι] (c : ℝ) {d : ℕ} (hd : 2 ≤ d)
    (hc : c = 1 / ((d : ℝ) - 1)) (hcard : Fintype.card ι = d - 1) :
    c * (Fintype.card ι : ℝ) = 1 := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  have hpos : 0 < (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd1
    rw [hcast] at this
    linarith
  rw [hc, hcard, hcast]
  exact one_div_mul_cancel hpos.ne'

/-- The averaged coefficient is majorized by `2 Λ_K`. -/
theorem abs_combinedCoeff_le
    (K : Type) [Field K] [NumberField K] (c : ℝ)
    {ι : Type} [Fintype ι] {m : ι → Ideal (𝓞 K)}
    (χ : ∀ i, DedekindZetaZeroFree.RayClassCharacter K (m i))
    {d : ℕ} (hd : 2 ≤ d) (hc : c = 1 / ((d : ℝ) - 1))
    (hcard : Fintype.card ι = d - 1)
    (hnorm : ∀ i, ∀ I : Ideal (𝓞 K), ‖χ i I‖ ≤ 1) (n : ℕ) :
    |combinedCoeff K c χ n| ≤ 2 * New.vonMangoldtK K n := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  have hpos : 0 < (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd1
    rw [hcast] at this
    linarith
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hsumabs : |∑ i, (New.vonMangoldtRay K (χ i) n).re| ≤
      (Fintype.card ι : ℝ) * New.vonMangoldtK K n := by
    calc
      _ ≤ ∑ i, |(New.vonMangoldtRay K (χ i) n).re| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, New.vonMangoldtK K n := by
        apply Finset.sum_le_sum
        intro i _
        exact rayReCoeff_abs_le K (χ i) (hnorm i) n
      _ = _ := by simp
  unfold combinedCoeff
  calc
    |New.vonMangoldtK K n - c * ∑ i, (New.vonMangoldtRay K (χ i) n).re| ≤
        |New.vonMangoldtK K n| + |c * ∑ i, (New.vonMangoldtRay K (χ i) n).re| :=
      abs_sub _ _
    _ = New.vonMangoldtK K n + c * |∑ i, (New.vonMangoldtRay K (χ i) n).re| := by
      rw [abs_of_nonneg (New.vonMangoldtK_nonneg K n), abs_mul, abs_of_nonneg hc0]
    _ ≤ New.vonMangoldtK K n + c * ((Fintype.card ι : ℝ) * New.vonMangoldtK K n) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumabs hc0)
    _ = 2 * New.vonMangoldtK K n := by
      have hw := combinedCoeff_weight_eq_one (ι := ι) c hd hc hcard
      calc
        _ = New.vonMangoldtK K n +
            (c * (Fintype.card ι : ℝ)) * New.vonMangoldtK K n := by ring
        _ = _ := by rw [hw]; ring

/-- Cancellation below `T` for the averaged coefficient. -/
theorem combinedCoeff_eq_zero_of_degree_lt
    (K : Type) [Field K] [NumberField K] (c : ℝ)
    {ι : Type} [Fintype ι] {m : ι → Ideal (𝓞 K)}
    (χ : ∀ i, DedekindZetaZeroFree.RayClassCharacter K (m i))
    {d : ℕ} (hd : 2 ≤ d) (hc : c = 1 / ((d : ℝ) - 1))
    (hcard : Fintype.card ι = d - 1)
    (hsmall : ∀ i n, n < d →
      New.vonMangoldtRay K (χ i) n = (New.vonMangoldtK K n : ℂ)) :
    ∀ {n : ℕ}, n < d → combinedCoeff K c χ n = 0 := by
  intro n hn
  have hsum : (∑ i, (New.vonMangoldtRay K (χ i) n).re) =
      (Fintype.card ι : ℝ) * New.vonMangoldtK K n := by
    simp_rw [hsmall _ n hn, Complex.ofReal_re]
    simp
  unfold combinedCoeff
  rw [hsum]
  have hw := combinedCoeff_weight_eq_one (ι := ι) c hd hc hcard
  calc
    _ = New.vonMangoldtK K n -
        (c * (Fintype.card ι : ℝ)) * New.vonMangoldtK K n := by ring
    _ = 0 := by rw [hw]; ring

/-- General-`T` form of cancellation below the threshold. -/
theorem combinedCoeff_eq_zero_of_lt
    (K : Type) [Field K] [NumberField K] (c : ℝ)
    {ι : Type} [Fintype ι] {m : ι → Ideal (𝓞 K)}
    (χ : ∀ i, DedekindZetaZeroFree.RayClassCharacter K (m i))
    {d T : ℕ} (hd : 2 ≤ d) (hc : c = 1 / ((d : ℝ) - 1))
    (hcard : Fintype.card ι = d - 1)
    (hsmall : ∀ i n, n < T →
      New.vonMangoldtRay K (χ i) n = (New.vonMangoldtK K n : ℂ))
    {n : ℕ} (hn : n < T) : combinedCoeff K c χ n = 0 := by
  have hsum : (∑ i, (New.vonMangoldtRay K (χ i) n).re) =
      (Fintype.card ι : ℝ) * New.vonMangoldtK K n := by
    simp_rw [hsmall _ n hn, Complex.ofReal_re]
    simp
  unfold combinedCoeff
  rw [hsum]
  have hw := combinedCoeff_weight_eq_one (ι := ι) c hd hc hcard
  calc
    _ = New.vonMangoldtK K n -
        (c * (Fintype.card ι : ℝ)) * New.vonMangoldtK K n := by ring
    _ = 0 := by rw [hw]; ring

/-- Sharp tail bound for the averaged coefficient when the base cubic field
has degree three. -/
theorem abs_dirichletQ_combinedCoeff_le
    (K : Type) [Field K] [NumberField K] (c : ℝ)
    {ι : Type} [Fintype ι] {m : ι → Ideal (𝓞 K)}
    (χ : ∀ i, DedekindZetaZeroFree.RayClassCharacter K (m i))
    {d T : ℕ} {σ : ℝ} (hdegree : Module.finrank ℚ K = 3)
    (hd : 2 ≤ d) (hc : c = 1 / ((d : ℝ) - 1))
    (hcard : Fintype.card ι = d - 1)
    (hnorm : ∀ i, ∀ I : Ideal (𝓞 K), ‖χ i I‖ ≤ 1)
    (hT : 1 ≤ T) (hσ : 2 ≤ σ)
    (hsmall : ∀ i n, n < T →
      New.vonMangoldtRay K (χ i) n = (New.vonMangoldtK K n : ℂ))
    (hK2 : Summable (dirichletTerm (New.vonMangoldtK K) 2))
    (hQ2 : Summable (dirichletTerm
      (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) 2)) :
    |dirichletQ (combinedCoeff K c χ) σ| ≤
      6 * rationalQ 2 * (T : ℝ) ^ (2 - σ) := by
  have hA0 (n : ℕ) : 0 ≤ 2 * New.vonMangoldtK K n :=
    mul_nonneg (by norm_num) (New.vonMangoldtK_nonneg _ _)
  have hA2 : Summable (dirichletTerm
      (fun n => 2 * New.vonMangoldtK K n) 2) := by
    apply (Summable.mul_left 2 hK2).congr
    intro n
    unfold dirichletTerm
    ring
  have hz (n : ℕ) (hn : n < T) : combinedCoeff K c χ n = 0 :=
    combinedCoeff_eq_zero_of_lt K c χ hd hc hcard hsmall hn
  have htail := abs_dirichletQ_le_shift hT hσ hA0
    (abs_combinedCoeff_le K c χ hd hc hcard hnorm) hz hA2
  rw [dirichletQ_const_mul] at htail
  have hKQ := fieldQ_le_finrank_rationalQ K hK2 hQ2
  rw [hdegree] at hKQ
  calc
    |dirichletQ (combinedCoeff K c χ) σ| ≤
        (T : ℝ) ^ (2 - σ) * (2 * fieldQ K 2) := htail
    _ ≤ (T : ℝ) ^ (2 - σ) * (2 * (3 * rationalQ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hKQ (by norm_num))
        (Real.rpow_nonneg (Nat.cast_nonneg T) _)
    _ = 6 * rationalQ 2 * (T : ℝ) ^ (2 - σ) := by ring

#print sig Elkies28.RouteE.rayReCoeff
#print sig Elkies28.RouteE.rayReCoeff_eq_rayRealCoeff
#print sig Elkies28.RouteE.LSeries_term_re_eq_dirichletTerm_rayReCoeff
#print sig Elkies28.RouteE.hasSum_dirichletTerm_rayReCoeff
#print sig Elkies28.RouteE.summable_dirichletTerm_rayReCoeff
#print sig Elkies28.RouteE.rayRealQ_eq_re_logDeriv
#print sig Elkies28.RouteE.dirichletQ_rayReCoeff_eq_re_logDeriv
#print sig Elkies28.RouteE.rayReCoeff_abs_le
#print sig Elkies28.RouteE.rayReCoeff_le_vonMangoldtK
#print sig Elkies28.RouteE.rayReCoeff_eq_of_vonMangoldt_eq
#print sig Elkies28.RouteE.fieldQ_eq_add_rayRealQ_of_factorization_finset
#print sig Elkies28.RouteE.fieldQ_eq_add_rayRealQ_of_factorization_prod
#print sig Elkies28.RouteE.summable_dirichletTerm_sum_rayReCoeff
#print sig Elkies28.RouteE.dirichletQ_sum_rayReCoeff
#print sig Elkies28.RouteE.combinedCoeff
#print sig Elkies28.RouteE.dirichletQ_combinedCoeff
#print sig Elkies28.RouteE.combinedCoeff_weight_eq_one
#print sig Elkies28.RouteE.abs_combinedCoeff_le
#print sig Elkies28.RouteE.combinedCoeff_eq_zero_of_degree_lt
#print sig Elkies28.RouteE.combinedCoeff_eq_zero_of_lt
#print sig Elkies28.RouteE.abs_dirichletQ_combinedCoeff_le

assert_axioms_only Elkies28.RouteE.rayReCoeff
assert_axioms_only Elkies28.RouteE.rayReCoeff_eq_rayRealCoeff
assert_axioms_only Elkies28.RouteE.LSeries_term_re_eq_dirichletTerm_rayReCoeff
assert_axioms_only Elkies28.RouteE.hasSum_dirichletTerm_rayReCoeff
assert_axioms_only Elkies28.RouteE.summable_dirichletTerm_rayReCoeff
assert_axioms_only Elkies28.RouteE.rayRealQ_eq_re_logDeriv
assert_axioms_only Elkies28.RouteE.dirichletQ_rayReCoeff_eq_re_logDeriv
assert_axioms_only Elkies28.RouteE.rayReCoeff_abs_le
assert_axioms_only Elkies28.RouteE.rayReCoeff_le_vonMangoldtK
assert_axioms_only Elkies28.RouteE.rayReCoeff_eq_of_vonMangoldt_eq
assert_axioms_only Elkies28.RouteE.fieldQ_eq_add_rayRealQ_of_factorization_finset
assert_axioms_only Elkies28.RouteE.fieldQ_eq_add_rayRealQ_of_factorization_prod
assert_axioms_only Elkies28.RouteE.summable_dirichletTerm_sum_rayReCoeff
assert_axioms_only Elkies28.RouteE.dirichletQ_sum_rayReCoeff
assert_axioms_only Elkies28.RouteE.combinedCoeff
assert_axioms_only Elkies28.RouteE.dirichletQ_combinedCoeff
assert_axioms_only Elkies28.RouteE.combinedCoeff_weight_eq_one
assert_axioms_only Elkies28.RouteE.abs_combinedCoeff_le
assert_axioms_only Elkies28.RouteE.combinedCoeff_eq_zero_of_degree_lt
assert_axioms_only Elkies28.RouteE.combinedCoeff_eq_zero_of_lt
assert_axioms_only Elkies28.RouteE.abs_dirichletQ_combinedCoeff_le

end Elkies28.RouteE
