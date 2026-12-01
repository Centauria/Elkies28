import Mathlib

open Complex

/-- Algebraic application of a completed functional equation. Here `Z` is the
meromorphic Dedekind-zeta continuation, `P = (s-1)Z`, `Ξ` is its completed
version, and `C`, `G` collect the nonzero elementary and gamma factors in the
open critical strip. -/
theorem dedekind_criticalStrip_of_right_halfplane_and_reflection
    (Z P Ξ C G : ℂ → ℂ)
    (hP : ∀ {s : ℂ}, 1 / 2 < s.re → P s ≠ 0)
    (hPZ : ∀ {s : ℂ}, s ≠ 1 → P s = (s - 1) * Z s)
    (hΞ : ∀ s : ℂ, Ξ s = C s * G s * Z s)
    (hfe : ∀ s : ℂ, Ξ s = Ξ (1 - s))
    (hfac : ∀ {s : ℂ}, 0 < s.re → s.re < 1 → C s ≠ 0 ∧ G s ≠ 0)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    Z ρ = 0 → ρ.re = 1 / 2 := by
  intro hZ
  have right_nz : ∀ {s : ℂ}, 1 / 2 < s.re → s ≠ 1 → Z s ≠ 0 := by
    intro s hs hs1 hZs
    have hp := hP hs
    rw [hPZ hs1, hZs, mul_zero] at hp
    exact hp rfl
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · have ht_re : 1 / 2 < (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have ht0 : 0 < (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have ht1 : (1 - ρ).re < 1 := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have ht_ne_one : 1 - ρ ≠ 1 := by
      intro ht
      have hρzero : ρ = 0 := sub_eq_self.mp ht
      rw [hρzero] at hρ0
      norm_num at hρ0
    have htZ : Z (1 - ρ) ≠ 0 := right_nz ht_re ht_ne_one
    have hXi : Ξ (1 - ρ) = 0 := by
      rw [← hfe ρ, hΞ ρ, hZ, mul_zero]
    have hprod : C (1 - ρ) * G (1 - ρ) * Z (1 - ρ) = 0 := by
      rwa [← hΞ]
    have hCG : C (1 - ρ) * G (1 - ρ) ≠ 0 :=
      mul_ne_zero (hfac ht0 ht1).1 (hfac ht0 ht1).2
    exact (htZ ((mul_eq_zero.mp hprod).resolve_left hCG)).elim
  · exact heq
  · have hρ_ne_one : ρ ≠ 1 := by
      intro h
      subst ρ
      norm_num at hρ1
    exact (right_nz hgt hρ_ne_one hZ).elim

#print axioms dedekind_criticalStrip_of_right_halfplane_and_reflection

/-- Nonvanishing of the exact factors in eq. (1.2) of the pinned report in the
open critical strip. -/
lemma dedekind_xi_factors_ne_zero
    (D : ℂ) (hD : D ≠ 0) (r₁ r₂ : ℕ)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    s * (1 - s) * D ^ (s / 2) ≠ 0 ∧
      Complex.Gammaℝ s ^ r₁ * Complex.Gammaℂ s ^ r₂ ≠ 0 := by
  have hs0_ne : s ≠ 0 := by
    intro h
    subst s
    norm_num at hs0
  have hs1_ne : s ≠ 1 := by
    intro h
    subst s
    norm_num at hs1
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1_ne)
  have hDpow : D ^ (s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, -⟩
    exact hD h0
  have hGammaC : Complex.Gammaℂ s ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_)
      (Complex.Gamma_ne_zero_of_re_pos hs0)
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, -⟩
    exact (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) h0
  exact ⟨mul_ne_zero (mul_ne_zero hs0_ne h1s) hDpow,
    mul_ne_zero (pow_ne_zero r₁ (Complex.Gammaℝ_ne_zero_of_re_pos hs0))
      (pow_ne_zero r₂ hGammaC)⟩

/-- Exact critical-strip application with the normalization
`Ξ(s)=s(1-s)D^(s/2)Γℝ(s)^r₁Γℂ(s)^r₂Z(s)` from report eq. (1.2).
Only `hPZ`, `hΞ`, and `hfe` remain as analytic identification premises after
`hP`; the gamma and elementary factors are discharged here. -/
theorem dedekind_criticalStrip_of_report_data
    (Z P Ξ : ℂ → ℂ) (D : ℂ) (hD : D ≠ 0) (r₁ r₂ : ℕ)
    (hP : ∀ {s : ℂ}, 1 / 2 < s.re → P s ≠ 0)
    (hPZ : ∀ {s : ℂ}, s ≠ 1 → P s = (s - 1) * Z s)
    (hΞ : ∀ s : ℂ, Ξ s =
      (s * (1 - s) * D ^ (s / 2)) *
        (Complex.Gammaℝ s ^ r₁ * Complex.Gammaℂ s ^ r₂) * Z s)
    (hfe : ∀ s : ℂ, Ξ s = Ξ (1 - s))
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) :
    Z ρ = 0 → ρ.re = 1 / 2 :=
  dedekind_criticalStrip_of_right_halfplane_and_reflection Z P Ξ
    (fun s ↦ s * (1 - s) * D ^ (s / 2))
    (fun s ↦ Complex.Gammaℝ s ^ r₁ * Complex.Gammaℂ s ^ r₂)
    hP hPZ hΞ hfe
    (fun hs0 hs1 ↦ dedekind_xi_factors_ne_zero D hD r₁ r₂ hs0 hs1) hρ0 hρ1

#print axioms dedekind_xi_factors_ne_zero
#print axioms dedekind_criticalStrip_of_report_data
