/-
Copyright: draft contributed to the Elkies-28 rank project.
-/
import Mathlib

/-!
# Triviality of the rational 2-torsion of the Elkies rank-28 curve

The target statement of the surrounding project is `finrank ℤ elkies28.Point = 28`.  The
present file proves **one genuinely available arithmetic-geometry input** of that
programme, and nothing about the rank itself:

  the curve `y² + xy + y = x³ - x² + a₄x + a₆` with the audited Elkies coefficients
  has no nontrivial rational 2-torsion.

Nothing here is conditional on an unproved hypothesis: the two inputs are

* a purely algebraic identity (§3), valid over an arbitrary commutative ring and
  connecting the 2-division cubic `4x³ + b₂x² + 2b₄x + b₆` with the Weierstrass
  equation, and
* a finite certificate modulo `p = 23` (§4), proved by kernel computation (`decide`
  over `ZMod 23`), together with a denominator descent over `ℚ` (a rational root of a
  cubic with integer coefficients and leading coefficient `4` has denominator `∣ 4`).

The reduction of "no rational root of the 2-division cubic" to "no nontrivial rational
2-torsion" is §3, and it is unconditional over any field of any characteristic except
that we use `DecidableEq` for the group law on points; no hypothesis of the shape
`W.IsElliptic` is needed for the affine point type, only the (unconditional) group law.

## Main results

* `Elkies28.twoDiv_eq_sq_sub` : `4x³ + b₂x² + 2b₄x + b₆ = (2y + a₁x + a₃)² - 4·W(x,y)`.
* `Elkies28.no_two_torsion_of_no_root` : a curve over a field whose 2-division cubic has
  no root has no nontrivial 2-torsion.
* `Elkies28.no_rat_root` : the 2-division cubic of the Elkies curve has no rational root.
* `Elkies28.elk28_no_two_torsion` : `2 • P = 0 → P = 0` for every rational point.
* `Elkies28.elk28_smul_two_injective` : doubling is injective on `E(ℚ)`.
-/

namespace Elkies28

open WeierstrassCurve

/-! ## 1. The audited coefficients

These are the `a₄`, `a₆` of the curve of `research/elkies28-rank/checks/StatementAudit.lean`
(the transcription is not the obligation here; it is data). -/

/-- `a₄` of the Elkies rank-28 curve. -/
def a4 : ℤ := -20067762415575526585033208209338542750930230312178956502

/-- `a₆` of the Elkies rank-28 curve. -/
def a6 : ℤ :=
  34481611795030556467032985690390720374855944359319180361266008296291939448732243429

/-- `b₂ = a₁² + 4a₂` for `a₁ = 1`, `a₂ = -1`. -/
def b2 : ℤ := -3

/-- `b₄ = 2a₄ + a₁a₃` for `a₁ = a₃ = 1`. -/
def b4 : ℤ := 2 * a4 + 1

/-- `b₆ = a₃² + 4a₆` for `a₃ = 1`. -/
def b6 : ℤ := 1 + 4 * a6

@[simp] theorem b4_eq : b4 = 2 * a4 + 1 := rfl

@[simp] theorem b6_eq : b6 = 1 + 4 * a6 := rfl

/-- The integer `2`-division cubic `4x³ + b₂x² + 2b₄x + b₆`. -/
def twoDivPoly (x : ℤ) : ℤ := 4 * x ^ 3 + b2 * x ^ 2 + 2 * b4 * x + b6

theorem twoDivPoly_eq (x : ℤ) :
    twoDivPoly x = 4 * x ^ 3 - 3 * x ^ 2 + (4 * a4 + 2) * x + (4 * a6 + 1) := by
  simp only [twoDivPoly, b2, b4, b6]; ring

/-! ## 2. The 2-division identity

For any Weierstrass curve `W` over a commutative ring and any `x y`,
`4x³ + b₂x² + 2b₄x + b₆ = (2y + a₁x + a₃)² - 4·W.polynomial(x,y)`.
In particular a point with `y = negY x y` (i.e. `2y + a₁x + a₃ = 0`) which lies on the
curve satisfies `4x³ + b₂x² + 2b₄x + b₆ = 0`. -/

theorem twoDiv_eq_sq_sub {R : Type*} [CommRing R] (W : Affine R) (x y : R) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ =
      (2 * y + W.a₁ * x + W.a₃) ^ 2 - 4 * W.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- Mathlib's `twoTorsionPolynomial` is `⟨4, b₂, 2b₄, b₆⟩`, i.e. its value at `x` is exactly the
`2`-division cubic used above. -/
theorem twoTorsionPolynomial_eval {R : Type*} [CommRing R] (W : Affine R) (x : R) :
    W.twoTorsionPolynomial.toPoly.eval x = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  simp only [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]

/-- A point of order dividing `2` on a curve over a field, whose `y`-coordinate is
fixed by the negation formula, gives a root of the `2`-division cubic. -/
theorem twoDiv_eq_zero_of_eq_negY {F : Type*} [Field F] (W : Affine F) {x y : F}
    (hEq : W.Equation x y) (hy : y = W.negY x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
  have h2 : 2 * y + W.a₁ * x + W.a₃ = 0 := by
    rw [Affine.negY] at hy
    linear_combination hy
  have hid := twoDiv_eq_sq_sub W x y
  rw [show W.polynomial.evalEval x y = 0 from hEq] at hid
  rw [hid, h2]
  ring

/-! ## 3. No `2`-division root implies trivial `2`-torsion -/

theorem no_two_torsion_of_no_root {F : Type*} [Field F] [DecidableEq F] (W : Affine F)
    (hroot : ∀ x : F, 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0) :
    ∀ P : W.Point, (2 : ℕ) • P = 0 → P = 0 := by
  intro P hP
  rw [two_nsmul] at hP
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exfalso
    by_cases hy : y = W.negY x y
    · exact hroot x (twoDiv_eq_zero_of_eq_negY W h.1 hy)
    · rw [Affine.Point.add_self_of_Y_ne hy] at hP
      exact Affine.Point.some_ne_zero _ hP

/-! ## 3b. Converse: a root of the `2`-division cubic gives a point of order `2` -/

/-- On a smooth curve over a field with `2 ≠ 0`, a root `x` of the `2`-division cubic
produces a nontrivial point of order `2`, namely `(x, -(a₁x + a₃)/2)`. -/
theorem exists_two_torsion_of_root {F : Type*} [Field F] [DecidableEq F]
    (W : Affine F) [W.IsElliptic] (h2 : (2 : F) ≠ 0) {x : F}
    (hx : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0) :
    ∃ P : W.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 := by
  have h4 : (4 : F) ≠ 0 := by
    have h44 : (4 : F) = 2 * 2 := by norm_num
    rw [h44]; exact mul_ne_zero h2 h2
  obtain ⟨y, hy2⟩ : ∃ y : F, 2 * y + W.a₁ * x + W.a₃ = 0 :=
    ⟨-(W.a₁ * x + W.a₃) / 2, by field_simp; ring⟩
  have hEq : W.polynomial.evalEval x y = 0 := by
    have hid := twoDiv_eq_sq_sub W x y
    rw [hy2] at hid
    rw [show (0 : F) ^ 2 = 0 from by norm_num, zero_sub] at hid
    rw [hx] at hid
    exact (mul_eq_zero.mp (neg_eq_zero.mp hid.symm)).resolve_left h4
  have hns : W.Nonsingular x y := (Affine.equation_iff_nonsingular (W := W)).mp hEq
  refine ⟨Affine.Point.some x y hns, Affine.Point.some_ne_zero hns, ?_⟩
  rw [two_nsmul]
  refine Affine.Point.add_self_of_Y_eq ?_
  rw [Affine.negY, show -y - W.a₁ * x - W.a₃ = -(y + W.a₁ * x + W.a₃) from by ring,
    eq_neg_iff_add_eq_zero]
  calc y + (y + W.a₁ * x + W.a₃) = 2 * y + W.a₁ * x + W.a₃ := by ring
    _ = 0 := hy2

/-- **Characterisation.** On a smooth curve over a field with `2 ≠ 0`, nontrivial `2`-torsion
exists exactly when the `2`-division cubic has a root. -/
theorem two_torsion_iff_root {F : Type*} [Field F] [DecidableEq F] (W : Affine F)
    [W.IsElliptic] (h2 : (2 : F) ≠ 0) :
    (∃ x : F, 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0) ↔
      ∃ P : W.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact exists_two_torsion_of_root W h2 hx
  · rintro ⟨P, hP0, hP⟩
    rw [two_nsmul] at hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP0
    · refine ⟨x, ?_⟩
      by_cases hy : y = W.negY x y
      · exact twoDiv_eq_zero_of_eq_negY W h.1 hy
      · rw [Affine.Point.add_self_of_Y_ne hy] at hP
        exact absurd hP (Affine.Point.some_ne_zero _)

/-- Mathlib-native form of `no_two_torsion_of_no_root`, phrased with `twoTorsionPolynomial`. -/
theorem no_two_torsion_of_no_root_poly {F : Type*} [Field F] [DecidableEq F] (W : Affine F)
    (hroot : ∀ x : F, W.twoTorsionPolynomial.toPoly.eval x ≠ 0) :
    ∀ P : W.Point, (2 : ℕ) • P = 0 → P = 0 := by
  refine no_two_torsion_of_no_root W ?_
  intro x hx
  exact hroot x (by rw [twoTorsionPolynomial_eval]; exact hx)

/-- Mathlib-native characterisation: nontrivial `2`-torsion exists exactly when Mathlib's
`twoTorsionPolynomial` has a root. -/
theorem two_torsion_iff_root_poly {F : Type*} [Field F] [DecidableEq F] (W : Affine F)
    [W.IsElliptic] (h2 : (2 : F) ≠ 0) :
    (∃ x : F, W.twoTorsionPolynomial.toPoly.eval x = 0) ↔
      ∃ P : W.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact (two_torsion_iff_root W h2).mp ⟨x, by rwa [twoTorsionPolynomial_eval] at hx⟩
  · rintro ⟨P, hP0, hP⟩
    obtain ⟨x, hx⟩ := (two_torsion_iff_root W h2).mpr ⟨P, hP0, hP⟩
    exact ⟨x, by rwa [twoTorsionPolynomial_eval]⟩

/-! ## 4. The modular certificate and the denominator descent

`p = 23` is the smallest odd prime for which the homogenised `2`-division cubic has no
root for every denominator `n` dividing `4`.  The three values `n = 1, 2, 4` are
covered by a single kernel computation. -/

/-- The homogenised `2`-division cubic `n³·f(m/n)` over `ZMod 23`. -/
def homPoly (n x : ZMod 23) : ZMod 23 :=
  4 * x ^ 3 - 3 * n * x ^ 2 + ((4 * a4 + 2 : ℤ) : ZMod 23) * n ^ 2 * x
    + ((4 * a6 + 1 : ℤ) : ZMod 23) * n ^ 3

theorem a4_cast_23 : ((4 * a4 + 2 : ℤ) : ZMod 23) = 3 := by decide

theorem a6_cast_23 : ((4 * a6 + 1 : ℤ) : ZMod 23) = 5 := by decide

/-- **Finite certificate.** No homogenised root modulo `23` for denominators `1, 2, 4`.
Proved by kernel evaluation; no `native_decide`, no axioms. -/
theorem no_root_mod23_hom :
    ∀ n : ZMod 23, (n = 1 ∨ n = 2 ∨ n = 4) → ∀ x : ZMod 23, homPoly n x ≠ 0 := by
  decide

/-- An integral solution of the homogenised equation has no denominator dividing `4`. -/
theorem no_hom_int_root (m : ℤ) (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4) :
    4 * m ^ 3 - 3 * m ^ 2 * (n : ℤ) + (4 * a4 + 2) * m * (n : ℤ) ^ 2
      + (4 * a6 + 1) * (n : ℤ) ^ 3 ≠ 0 := by
  intro H
  have key : homPoly (n : ZMod 23) (m : ZMod 23) = 0 := by
    have h' : ((4 * m ^ 3 - 3 * m ^ 2 * (n : ℤ) + (4 * a4 + 2) * m * (n : ℤ) ^ 2
        + (4 * a6 + 1) * (n : ℤ) ^ 3 : ℤ) : ZMod 23) = 0 := by
      rw [H]; simp
    rw [show ((4 * m ^ 3 - 3 * m ^ 2 * (n : ℤ) + (4 * a4 + 2) * m * (n : ℤ) ^ 2
          + (4 * a6 + 1) * (n : ℤ) ^ 3 : ℤ) : ZMod 23)
        = homPoly (n : ZMod 23) (m : ZMod 23) from by
      simp only [homPoly]; push_cast; ring] at h'
    exact h'
  have hn' : (n : ZMod 23) = 1 ∨ (n : ZMod 23) = 2 ∨ (n : ZMod 23) = 4 := by
    rcases hn with rfl | rfl | rfl <;> norm_num
  exact no_root_mod23_hom (n : ZMod 23) hn' (m : ZMod 23) key

/-- The `2`-division cubic has no integer root, by reduction modulo `23`. -/
theorem no_int_root (x : ℤ) : twoDivPoly x ≠ 0 := by
  rw [twoDivPoly_eq]
  intro hx
  exact no_hom_int_root x 1 (Or.inl rfl) (by
    simpa using hx)

/-- **The `2`-division cubic has no rational root.** -/
theorem no_rat_root (q : ℚ) :
    4 * q ^ 3 - 3 * q ^ 2 + (4 * (a4 : ℚ) + 2) * q + (4 * (a6 : ℚ) + 1) ≠ 0 := by
  intro hq
  set m : ℤ := q.num with hm
  set n : ℕ := q.den with hn
  have hnpos : 0 < n := by rw [hn]; exact q.den_pos
  have hcop : Nat.Coprime m.natAbs n := by rw [hm, hn]; exact q.reduced
  have hqeq : (m : ℚ) / (n : ℚ) = q := by
    rw [hm, hn]; exact_mod_cast Rat.num_div_den q
  -- the cleared equation over `ℚ`
  have hH_rat : 4 * (m : ℚ) ^ 3 - 3 * (m : ℚ) ^ 2 * (n : ℚ)
      + (4 * (a4 : ℚ) + 2) * (m : ℚ) * (n : ℚ) ^ 2
      + (4 * (a6 : ℚ) + 1) * (n : ℚ) ^ 3 = 0 := by
    have h1 : 4 * ((m : ℚ) / (n : ℚ)) ^ 3 - 3 * ((m : ℚ) / (n : ℚ)) ^ 2
        + (4 * (a4 : ℚ) + 2) * ((m : ℚ) / (n : ℚ)) + (4 * (a6 : ℚ) + 1) = 0 := by
      rw [hqeq]; exact hq
    have h2 := congrArg (fun t : ℚ => (n : ℚ) ^ 3 * t) h1
    rw [mul_zero] at h2
    field_simp at h2
    linarith [h2]
  -- the cleared equation over `ℤ`
  have hH : 4 * m ^ 3 - 3 * m ^ 2 * (n : ℤ) + (4 * a4 + 2) * m * (n : ℤ) ^ 2
      + (4 * a6 + 1) * (n : ℤ) ^ 3 = 0 := by
    have hcast : ((4 * m ^ 3 - 3 * m ^ 2 * (n : ℤ) + (4 * a4 + 2) * m * (n : ℤ) ^ 2
        + (4 * a6 + 1) * (n : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
      push_cast
      linarith [hH_rat]
    exact_mod_cast hcast
  -- `n` divides `4 * m³`, hence `n` divides `4`
  have hdvd : (n : ℤ) ∣ 4 * m ^ 3 := by
    refine ⟨3 * m ^ 2 - (4 * a4 + 2) * m * (n : ℤ) - (4 * a6 + 1) * (n : ℤ) ^ 2, ?_⟩
    linear_combination hH
  have hd4 : n ∣ 4 := by
    have h2 : (n : ℤ).natAbs ∣ (4 * m ^ 3).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    have h3 : n ∣ 4 * m.natAbs ^ 3 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
    have hc : n.Coprime (m.natAbs ^ 3) := (hcop.symm).pow_right 3
    exact hc.dvd_of_dvd_mul_right h3
  -- hence the denominator is `1`, `2` or `4`
  have hn14 : n = 1 ∨ n = 2 ∨ n = 4 := by
    have h4 : n ∣ 2 ^ 2 := by norm_num; exact hd4
    obtain ⟨k, hk, hkn⟩ := (Nat.dvd_prime_pow (p := 2) Nat.prime_two (m := 2) (i := n)).mp h4
    interval_cases k
    · exact Or.inl (by simpa using hkn)
    · exact Or.inr (Or.inl (by simpa using hkn))
    · exact Or.inr (Or.inr (by simpa using hkn))
  exact no_hom_int_root m n hn14 hH

/-! ## 5. The Elkies curve and its trivial `2`-torsion -/

/-- The audited affine model of the Elkies rank-28 curve over `ℚ`. -/
def elk28 : Affine ℚ where
  a₁ := 1
  a₂ := -1
  a₃ := 1
  a₄ := a4
  a₆ := a6

@[simp] theorem elk28_a1 : elk28.a₁ = 1 := rfl

@[simp] theorem elk28_a2 : elk28.a₂ = -1 := rfl

@[simp] theorem elk28_a3 : elk28.a₃ = 1 := rfl

@[simp] theorem elk28_a4 : elk28.a₄ = a4 := rfl

@[simp] theorem elk28_a6 : elk28.a₆ = a6 := rfl

theorem elk28_b2 : elk28.b₂ = -3 := by
  simp only [elk28, WeierstrassCurve.b₂]; norm_num

theorem elk28_b4 : elk28.b₄ = 2 * (a4 : ℚ) + 1 := by
  simp only [elk28, WeierstrassCurve.b₄]; ring

theorem elk28_b6 : elk28.b₆ = 1 + 4 * (a6 : ℚ) := by
  simp only [elk28, WeierstrassCurve.b₆]; ring

/-- The `2`-division cubic of the Elkies curve has no rational root. -/
theorem elk28_twoDiv_no_root (x : ℚ) :
    4 * x ^ 3 + elk28.b₂ * x ^ 2 + 2 * elk28.b₄ * x + elk28.b₆ ≠ 0 := by
  rw [elk28_b2, elk28_b4, elk28_b6]
  intro h
  refine no_rat_root x ?_
  linear_combination h

/-- `elk28` is an elliptic curve: its discriminant is nonzero (the audited factorisation of
`Δ` is in `research/elkies28-rank/checks/StatementAudit.lean`; here it is recomputed). -/
theorem elk28_Δ_ne_zero : elk28.Δ ≠ 0 := by
  simp only [elk28, a4, a6, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

instance elk28IsElliptic : elk28.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr elk28_Δ_ne_zero

/-- Mathlib-native form for the Elkies curve: `twoTorsionPolynomial` has no rational root. -/
theorem elk28_twoTorsionPolynomial_no_root (x : ℚ) :
    elk28.twoTorsionPolynomial.toPoly.eval x ≠ 0 := by
  rw [twoTorsionPolynomial_eval]
  exact elk28_twoDiv_no_root x

/-- **The rational 2-torsion of the Elkies curve is trivial.** -/
theorem elk28_no_two_torsion : ∀ P : elk28.Point, (2 : ℕ) • P = 0 → P = 0 :=
  no_two_torsion_of_no_root elk28 elk28_twoDiv_no_root

/-- Interface form: `E(ℚ)` has no nontrivial `2`-torsion. -/
def HasNoTwoTorsion (W : Affine ℚ) : Prop := ∀ P : W.Point, (2 : ℕ) • P = 0 → P = 0

theorem elk28_hasNoTwoTorsion : HasNoTwoTorsion elk28 := elk28_no_two_torsion

/-- In an abelian group without `2`-torsion the doubling map is injective. -/
theorem smul_two_injective_of_no_two_torsion {A : Type*} [AddCommGroup A]
    (h : ∀ a : A, (2 : ℕ) • a = 0 → a = 0) :
    Function.Injective (fun a : A => (2 : ℕ) • a) := by
  intro a b hab
  have hab' : (2 : ℕ) • a = (2 : ℕ) • b := hab
  have h0 : (2 : ℕ) • (a - b) = 0 := by
    rw [nsmul_sub, hab', sub_self]
  have := h (a - b) h0
  exact sub_eq_zero.mp this

/-- Doubling is injective on the rational points of the Elkies curve. -/
theorem elk28_smul_two_injective :
    Function.Injective (fun P : elk28.Point => (2 : ℕ) • P) :=
  smul_two_injective_of_no_two_torsion elk28_no_two_torsion

/-- The `2`-division characterisation, instantiated: both sides are false for the Elkies curve. -/
theorem elk28_two_torsion_iff_root_poly :
    ¬ (∃ x : ℚ, elk28.twoTorsionPolynomial.toPoly.eval x = 0) ∧
      ¬ (∃ P : elk28.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) := by
  constructor
  · rintro ⟨x, hx⟩
    exact elk28_twoTorsionPolynomial_no_root x hx
  · rintro ⟨P, hP0, hP⟩
    exact hP0 (elk28_no_two_torsion P hP)

/-! ## 5b. The 2-primary torsion, and the exact limit of the statement -/

/-- If the only `2`-torsion of an abelian group is trivial, then it has no `2`-power
torsion at all. -/
theorem smul_pow_two_eq_zero {A : Type*} [AddCommGroup A]
    (h : ∀ a : A, (2 : ℕ) • a = 0 → a = 0) :
    ∀ (k : ℕ) (a : A), (2 ^ k : ℕ) • a = 0 → a = 0 := by
  intro k
  induction k with
  | zero =>
    intro a ha
    simpa using ha
  | succ k ih =>
    intro a ha
    rw [pow_succ', mul_nsmul'] at ha
    exact ih a (h _ ha)

/-- The whole `2`-primary torsion of the Elkies curve is trivial. -/
theorem elk28_two_pow_torsion_trivial (k : ℕ) (P : elk28.Point) :
    (2 ^ k : ℕ) • P = 0 → P = 0 :=
  smul_pow_two_eq_zero elk28_no_two_torsion k P

/-- **Honest limit.** Trivial `2`-torsion does not imply torsion-freeness: `ZMod 3` has no
`2`-torsion and a non-trivial element of order `3`.  Hence `elk28_no_two_torsion` may not
be used as (and does not give) `NoZeroSMulDivisors ℤ elk28.Point`; excluding odd torsion
is a separate obligation. -/
theorem two_torsion_trivial_not_torsion_free :
    (∀ a : ZMod 3, (2 : ℕ) • a = 0 → a = 0) ∧ ¬ NoZeroSMulDivisors ℤ (ZMod 3) := by
  constructor
  · decide
  · intro h
    have h3 : (3 : ℤ) • (1 : ZMod 3) = 0 := by
      decide
    rcases h.eq_zero_or_eq_zero_of_smul_eq_zero h3 with h' | h'
    · norm_num at h'
    · norm_num at h'


end Elkies28

/-! ## 6. Axiom audit -/

#print axioms Elkies28.twoDiv_eq_sq_sub
#print axioms Elkies28.twoDiv_eq_zero_of_eq_negY
#print axioms Elkies28.no_two_torsion_of_no_root
#print axioms Elkies28.exists_two_torsion_of_root
#print axioms Elkies28.two_torsion_iff_root
#print axioms Elkies28.twoTorsionPolynomial_eval
#print axioms Elkies28.no_two_torsion_of_no_root_poly
#print axioms Elkies28.two_torsion_iff_root_poly
#print axioms Elkies28.elk28_Δ_ne_zero
#print axioms Elkies28.elk28IsElliptic
#print axioms Elkies28.elk28_twoTorsionPolynomial_no_root
#print axioms Elkies28.elk28_two_torsion_iff_root_poly
#print axioms Elkies28.a4_cast_23
#print axioms Elkies28.a6_cast_23
#print axioms Elkies28.no_root_mod23_hom
#print axioms Elkies28.no_hom_int_root
#print axioms Elkies28.no_int_root
#print axioms Elkies28.no_rat_root
#print axioms Elkies28.elk28_b2
#print axioms Elkies28.elk28_b4
#print axioms Elkies28.elk28_b6
#print axioms Elkies28.elk28_twoDiv_no_root
#print axioms Elkies28.elk28_no_two_torsion
#print axioms Elkies28.elk28_hasNoTwoTorsion
#print axioms Elkies28.smul_two_injective_of_no_two_torsion
#print axioms Elkies28.elk28_smul_two_injective
#print axioms Elkies28.smul_pow_two_eq_zero
#print axioms Elkies28.elk28_two_pow_torsion_trivial
#print axioms Elkies28.two_torsion_trivial_not_torsion_free
