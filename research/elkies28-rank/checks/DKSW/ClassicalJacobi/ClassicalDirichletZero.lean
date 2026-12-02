import ClassicalFloorDiff

/-!
# Dirichlet values at zero and the finite Jacobi dictionary

The conditional sawtooth boundary value is deliberately kept as an explicit
argument.  This file proves the remaining normalization and finite-sum work:
the Hurwitz functional equation at `s = 1`, the value of an odd `ZMod`
`L`-function at zero, and its composition with the checked `floorDiff` formula.
No analytic continuation at the boundary is assumed beyond the displayed
`sinZeta` argument.
-/

noncomputable section

namespace New.OddPart

open Complex Real Set Finset HurwitzZeta QZ ZMod
open scoped Real

/-- The odd Hurwitz functional equation at `s = 1`, with all Gamma and
trigonometric factors evaluated. -/
lemma hurwitzZetaOdd_zero_eq_sinZeta_div_pi (a : UnitAddCircle) :
    hurwitzZetaOdd a 0 = sinZeta a 1 / (π : ℂ) := by
  have h := hurwitzZetaOdd_one_sub a (s := (1 : ℂ)) (fun n ↦ by
    intro hn
    have hr := congrArg Complex.re hn
    norm_num only [one_re, neg_re, natCast_re] at hr
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  norm_num [Complex.Gamma_one, Complex.cpow_neg_one] at h
  rw [h]
  field_simp [Real.pi_ne_zero]

variable {N : ℕ} [NeZero N]

/-- At a nonzero residue, the sawtooth boundary value gives the odd Hurwitz
value at zero.  The zero residue is handled separately by oddness below. -/
lemma hurwitzZetaOdd_zero_eq_one_half_sub_of_sinZeta {a : ZMod N} (ha : a ≠ 0)
    (hsin : ∀ x : ℝ, x ∈ Set.Ioo 0 1 →
      sinZeta x 1 = (π : ℂ) * (1 / 2 - (x : ℂ))) :
    hurwitzZetaOdd (ZMod.toAddCircle a) 0 =
      (1 / 2 : ℂ) - (a.val : ℂ) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hx : ((a.val : ℝ) / N) ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (by exact_mod_cast ZMod.val_pos.mpr ha) hN
    · exact (div_lt_one hN).mpr (by exact_mod_cast a.val_lt)
  rw [hurwitzZetaOdd_zero_eq_sinZeta_div_pi, ZMod.toAddCircle_apply, hsin _ hx]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The generalized first Bernoulli sum evaluates an odd periodic `L`-function
at zero.  The only nonalgebraic input is the pointwise conditional sawtooth
boundary value; oddness disposes both of its constant term and of residue zero. -/
lemma LFunction_apply_zero_of_odd_of_sinZeta {Φ : ZMod N → ℂ} (hΦ : Φ.Odd)
    (hsin : ∀ x : ℝ, x ∈ Set.Ioo 0 1 →
      sinZeta x 1 = (π : ℂ) * (1 / 2 - (x : ℂ))) :
    ZMod.LFunction Φ 0 = -(∑ a : ZMod N, Φ a * (a.val : ℂ)) / N := by
  have hterm (a : ZMod N) : Φ a * hurwitzZetaOdd (ZMod.toAddCircle a) 0 =
      Φ a * ((1 / 2 : ℂ) - (a.val : ℂ) / N) := by
    by_cases ha : a = 0
    · subst a
      rw [hΦ.map_zero]
      simp
    · rw [hurwitzZetaOdd_zero_eq_one_half_sub_of_sinZeta ha hsin]
  rw [ZMod.LFunction_def_odd hΦ, neg_zero, cpow_zero, one_mul]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  have hfirst : (∑ a : ZMod N, Φ a * (1 / 2 : ℂ)) =
      (∑ a : ZMod N, Φ a) * (1 / 2 : ℂ) := by rw [Finset.sum_mul]
  rw [hfirst, hΦ.sum_eq_zero, zero_mul, zero_sub]
  have hsecond : (∑ a : ZMod N, Φ a * ((a.val : ℂ) / N)) =
      (∑ a : ZMod N, Φ a * (a.val : ℂ)) / N := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hsecond]
  exact (neg_div _ _).symm

/-- Dirichlet `L(χ,0)` is minus the first generalized Bernoulli sum for an odd
Dirichlet character. -/
lemma dirichlet_LFunction_apply_zero_of_odd_of_sinZeta (χ : DirichletCharacter ℂ N)
    (hχ : χ.Odd)
    (hsin : ∀ x : ℝ, x ∈ Set.Ioo 0 1 →
      sinZeta x 1 = (π : ℂ) * (1 / 2 - (x : ℂ))) :
    χ.LFunction 0 = -(∑ a : ZMod N, χ a * (a.val : ℂ)) / N :=
  LFunction_apply_zero_of_odd_of_sinZeta hχ.to_fun hsin

/-- Changing to a multiple level preserves oddness. -/
lemma odd_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (hχ : χ.Odd) :
    (DirichletCharacter.changeLevel hMN χ).Odd := by
  change (DirichletCharacter.changeLevel hMN χ) (-1) = -1
  rw [show (-1 : ZMod N) = ((-1 : (ZMod N)ˣ) : ZMod N) by simp,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ hMN]
  change χ (ZMod.cast (-1 : ZMod N)) = -1
  rw [ZMod.cast_neg hMN, ZMod.cast_one hMN]
  exact hχ

/-- The first Bernoulli sum at an imprimitive level is the original-level sum
multiplied by the depleted Dirichlet Euler factors.  Factors at primes dividing
`N` are kept exactly; those already dividing `M` are simply equal to one. -/
theorem bernoulli_sum_changeLevel_zero {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (hχ : χ.Odd)
    (hsin : ∀ x : ℝ, x ∈ Set.Ioo 0 1 →
      sinZeta x 1 = (π : ℂ) * (1 / 2 - (x : ℂ))) :
    -(∑ a : ZMod N, DirichletCharacter.changeLevel hMN χ a * (a.val : ℂ)) / N =
      (-(∑ a : ZMod M, χ a * (a.val : ℂ)) / M) *
        ∏ p ∈ N.primeFactors, (1 - χ p) := by
  have hodd := odd_changeLevel hMN χ hχ
  calc
    _ = (DirichletCharacter.changeLevel hMN χ).LFunction 0 :=
      (dirichlet_LFunction_apply_zero_of_odd_of_sinZeta _ hodd hsin).symm
    _ = χ.LFunction 0 * ∏ p ∈ N.primeFactors, (1 - χ p) := by
      simpa using DirichletCharacter.LFunction_changeLevel hMN χ
        (s := (0 : ℂ)) (.inr zero_ne_one)
    _ = _ := by rw [dirichlet_LFunction_apply_zero_of_odd_of_sinZeta χ hχ hsin]

variable {c : ℕ}

/-- The direct Jacobi valuation/Dirichlet-`L` dictionary.  Together with the
conditional sawtooth boundary value, the checked finite `floorDiff` formula
needs no separate Bernoulli-value input. -/
theorem sum_mul_floorDiff_eq_neg_two_mul_mul_LFunction_zero
    (χ : DirichletCharacter ℂ N) (hχ : χ.Odd) (hc : c.Coprime N)
    (hsin : ∀ x : ℝ, x ∈ Set.Ioo 0 1 →
      sinZeta x 1 = (π : ℂ) * (1 / 2 - (x : ℂ))) :
    (∑ a : ZMod N, χ a * (floorDiff c (ofZMod N a) : ℂ)) =
      -2 * ((c : ℂ) - (χ c)⁻¹) * χ.LFunction 0 := by
  rw [sum_mul_floorDiff_eq_bernoulli_sum χ hχ hc,
    dirichlet_LFunction_apply_zero_of_odd_of_sinZeta χ hχ hsin]
  ring

#print axioms New.OddPart.hurwitzZetaOdd_zero_eq_sinZeta_div_pi
#print axioms New.OddPart.hurwitzZetaOdd_zero_eq_one_half_sub_of_sinZeta
#print axioms New.OddPart.LFunction_apply_zero_of_odd_of_sinZeta
#print axioms New.OddPart.dirichlet_LFunction_apply_zero_of_odd_of_sinZeta
#print axioms New.OddPart.odd_changeLevel
#print axioms New.OddPart.bernoulli_sum_changeLevel_zero
#print axioms New.OddPart.sum_mul_floorDiff_eq_neg_two_mul_mul_LFunction_zero

end New.OddPart
