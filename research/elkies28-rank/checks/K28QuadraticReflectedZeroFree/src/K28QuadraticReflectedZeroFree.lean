import K28QuadraticZeroFree

/-!
# Reflected zero-free strip for the K28 quadratic overfields

The existing Cureton--Thorner input proves nonvanishing for `31 / 32 < Re s`.
The completed Dedekind functional equation reflects that input into the open
strip `0 < Re s < 1 / 32`. Consequently every zero of the meromorphic
Dedekind continuation in the open critical strip has real part in the closed
interval `[1 / 32, 31 / 32]`.

This is a genuine but bounded critical-region improvement. It does **not**
prove the half-plane premise `1 / 2 < Re s → P s ≠ 0`, GRH, or BDF generation.
All instantiations below use the actual `K28Backward.classQuadraticH` fields.
-/

open scoped NumberField Classical
open New NumberField

noncomputable section

namespace ElkiesAnalyticInterface

/-- Reflection of the proved right half-plane zero-free region across
`s ↦ 1 - s`. The gamma factor is harmless since `0 < s.re`. -/
theorem P_ne_zero_of_re_pos_of_re_lt_one_div_32
    (F : Type) [Field F] [NumberField F]
    {s : ℂ} (hs0 : 0 < s.re) (hs : s.re < 1 / 32) : P F s ≠ 0 := by
  intro hszero
  let Λ := (New.exists_completedDedekindZeta_fe F).choose
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hs0ne : s ≠ 0 := by
    intro h
    rw [h] at hs0
    simp at hs0
  have hΛdiff := (New.exists_completedDedekindZeta_fe F).choose_spec.1
  have hΛfe := (New.exists_completedDedekindZeta_fe F).choose_spec.2.1
  have hΛζ := (New.exists_completedDedekindZeta_fe F).choose_spec.2.2
  have hZ : Zc F Λ s = 0 := by
    have hp := P_eq_mul_Z (F := F) Λ hΛdiff hΛζ hs0 hs1
    rw [hszero] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (sub_ne_zero.mpr hs1)
  have hΛs : Λ s = 0 := by
    have h := gam_mul_Zc (F := F) Λ hs0
    rw [hZ, mul_zero] at h
    exact h.symm
  have hΛreflect : Λ (1 - s) = 0 := by
    calc
      Λ (1 - s) = Λ s := (hΛfe s hs0ne hs1).symm
      _ = 0 := hΛs
  have hZreflect : Zc F Λ (1 - s) = 0 := by
    show Λ (1 - s) *
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal F (1 - s) = 0
    rw [hΛreflect, zero_mul]
  have href0 : 0 < (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have href1 : (1 : ℂ) - s ≠ 1 := by
    intro h
    apply hs0ne
    linear_combination -h
  have hpreflect : P F (1 - s) = 0 := by
    rw [P_eq_mul_Z (F := F) Λ hΛdiff hΛζ href0 href1, hZreflect, mul_zero]
  have hrefgt : 31 / 32 < (1 - s).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hnz : P F (1 - s) ≠ 0 :=
    New.entireRayHeckeL_ne_zero_of_re_gt F (by simp)
      (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)) hrefgt
  exact hnz hpreflect

/-- The pinned functional equation and the two reflected zero-free strips
confine every zero of the meromorphic Dedekind continuation in the open
critical strip to `1 / 32 ≤ Re ρ ≤ 31 / 32`. -/
theorem criticalStrip_zero_re_bounds_of_pinned
    (F : Type) [Field F] [NumberField F]
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hZ : Zc F (New.exists_completedDedekindZeta_fe F).choose ρ = 0) :
    1 / 32 ≤ ρ.re ∧ ρ.re ≤ 31 / 32 := by
  have hρ1ne : ρ ≠ 1 := by
    intro h
    rw [h] at hρ1
    norm_num at hρ1
  have hΛdiff := (New.exists_completedDedekindZeta_fe F).choose_spec.1
  have hΛζ := (New.exists_completedDedekindZeta_fe F).choose_spec.2.2
  have hPzero : P F ρ = 0 := by
    rw [P_eq_mul_Z (F := F) _ hΛdiff hΛζ hρ0 hρ1ne, hZ, mul_zero]
  constructor
  · by_contra hnot
    have hlt : ρ.re < 1 / 32 := lt_of_not_ge hnot
    exact P_ne_zero_of_re_pos_of_re_lt_one_div_32 F hρ0 hlt hPzero
  · by_contra hnot
    have hgt : 31 / 32 < ρ.re := lt_of_not_ge hnot
    have hnz : P F ρ ≠ 0 :=
      New.entireRayHeckeL_ne_zero_of_re_gt F (by simp)
        (New.normRayClassChar F (1 : DirichletCharacter ℂ 1)) hgt
    exact hnz hPzero

#print sig P_ne_zero_of_re_pos_of_re_lt_one_div_32
#print sig criticalStrip_zero_re_bounds_of_pinned
#print axioms P_ne_zero_of_re_pos_of_re_lt_one_div_32
#print axioms criticalStrip_zero_re_bounds_of_pinned

end ElkiesAnalyticInterface

namespace K28Backward

open ElkiesAnalyticInterface

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- Actual K28 quadratic-overfield nonvanishing in the reflected open strip.
For a nonprincipal quadratic class character this is the same totally real
quadratic field selected by the backward BDF dictionary. -/
theorem k28_classQuadraticH_poleRemovedZeta_ne_zero_of_re_pos_lt_one_div_32
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ)
    {s : ℂ} (hs0 : 0 < s.re) (hs : s.re < 1 / 32) :
    ElkiesAnalyticInterface.P (classQuadraticH κ) s ≠ 0 :=
  ElkiesAnalyticInterface.P_ne_zero_of_re_pos_of_re_lt_one_div_32
    (classQuadraticH κ) hs0 hs

/-- Actual K28 quadratic-overfield critical-zero localization. In particular,
zeros cannot approach the boundaries `Re = 0` or `Re = 1` arbitrarily closely
within the open critical strip. -/
theorem k28_classQuadraticH_critical_zero_re_bounds
    (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hZ : ElkiesAnalyticInterface.Zc (classQuadraticH κ)
      (New.exists_completedDedekindZeta_fe (classQuadraticH κ)).choose ρ = 0) :
    1 / 32 ≤ ρ.re ∧ ρ.re ≤ 31 / 32 :=
  ElkiesAnalyticInterface.criticalStrip_zero_re_bounds_of_pinned
    (classQuadraticH κ) hρ0 hρ1 hZ

/-- The nonprincipal quadratic Artin--Hecke factor itself is nonzero in the
new reflected strip. This uses the actual degree-two factorization; it is not
an additional nonvanishing hypothesis. -/
theorem k28_classCharacter_artinHeckeL_ne_zero_of_re_pos_lt_one_div_32
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1)
    {s : ℂ} (hs0 : 0 < s.re) (hs : s.re < 1 / 32) :
    New.QZChar.artinHeckeL (galoisQZOfClassCharacter κ) s ≠ 0 := by
  intro hszero
  have hfactor := k28_classQuadraticH_poleRemovedZeta_factorization hκ2 hκ s
  have hPleft := k28_classQuadraticH_poleRemovedZeta_ne_zero_of_re_pos_lt_one_div_32
    κ hs0 hs
  apply hPleft
  rw [hfactor, hszero, mul_zero]

/-- The backward dictionary's actual nonprincipal modulus-one ray character
has the reflected nonvanishing as well. The statement retains the exact prime
evaluations and Artin--Hecke identification used by the BDF selector. -/
theorem k28_ray_class_nonvanishing_of_re_pos_lt_one_div_32
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) :
    ∃ (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
      (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
      m = ⊤ ∧ ¬ χ.IsPrincipal ∧
      (∀ v : New.FinPlace K28Cubic.K,
        χ v.asIdeal = (New.qzToComplex (κ v.classGroupMk) : ℂ)) ∧
      New.entireRayHeckeL K28Cubic.K χ =
        New.QZChar.artinHeckeL (galoisQZOfClassCharacter κ) ∧
      ∀ {s : ℂ}, 0 < s.re → s.re < 1 / 32 →
        New.entireRayHeckeL K28Cubic.K χ s ≠ 0 := by
  obtain ⟨m, hm, χ, htop, hnonprincipal, hprime, hL⟩ :=
    k28_ray_class_dictionary hκ2 hκ
  refine ⟨m, hm, χ, htop, hnonprincipal, hprime, hL, ?_⟩
  intro s hs0 hs
  rw [hL]
  exact k28_classCharacter_artinHeckeL_ne_zero_of_re_pos_lt_one_div_32 hκ2 hκ hs0 hs

#print sig k28_classQuadraticH_poleRemovedZeta_ne_zero_of_re_pos_lt_one_div_32
#print sig k28_classQuadraticH_critical_zero_re_bounds
#print sig k28_classCharacter_artinHeckeL_ne_zero_of_re_pos_lt_one_div_32
#print sig k28_ray_class_nonvanishing_of_re_pos_lt_one_div_32
#print axioms k28_classQuadraticH_poleRemovedZeta_ne_zero_of_re_pos_lt_one_div_32
#print axioms k28_classQuadraticH_critical_zero_re_bounds
#print axioms k28_classCharacter_artinHeckeL_ne_zero_of_re_pos_lt_one_div_32
#print axioms k28_ray_class_nonvanishing_of_re_pos_lt_one_div_32

end K28Backward
