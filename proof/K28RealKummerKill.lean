/-
Selectively restored real-sign descent and localized norm-image inputs.
The exact rank theorem remains conditional on the genuine localized S-integer
class 2-rank being at most 13; no arithmetic input is silently introduced here.
-/
import UnitRankTransport
import FactorRingTransport
import BadPrimePlaces
import TotalRealK28

open Module Polynomial WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

set_option maxHeartbeats 1000000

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


end Elkies28

namespace Elkies28.LocalNorm

/-- A nonzero functional kills a subspace of codimension at least one.  In
particular, if the ambient space has dimension at most 29, the killed subspace
has dimension at most 28. -/
theorem finrank_le_28_of_dim_le_29_of_ne_zero_of_le_ker
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (U : Submodule (ZMod 2) V) (φ : V →ₗ[ZMod 2] ZMod 2)
    (hφ : φ ≠ 0) (hU : U ≤ φ.ker) (hV : finrank (ZMod 2) V ≤ 29) :
    finrank (ZMod 2) U ≤ 28 := by
  by_contra h
  have hU29 : 29 ≤ finrank (ZMod 2) U := by omega
  have hUV : finrank (ZMod 2) U ≤ finrank (ZMod 2) V := Submodule.finrank_le U
  have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  apply hφ
  ext x
  have hx : x ∈ φ.ker := hU (by rw [htop]; trivial)
  exact LinearMap.mem_ker.mp hx

end Elkies28.LocalNorm

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

noncomputable section

/-- The real Kummer map into the actual norm-restricted candidate space. -/
noncomputable def normMu : ElkiesDescent.e28Normal.Point →+ NormSel :=
  Elkies28.KummerNorm.normRestrictedMu
    (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    (fun _ hv => ElkiesDescent.e28Normal.isIntegralAt_of_notMem_badPrimes (𝓞 ℚ) hv)
    (fun _ hv => ElkiesDescent.e28Normal.valuation_discr_eq_one_of_notMem_badPrimes (𝓞 ℚ) hv)
    (fun x => K28NormForm.cubicX_no_rat_root x)

/-- The F2-module structure on the same actual candidate space used by
`dimNormSel`. -/
noncomputable instance normSelModule : Module (ZMod 2) NormSel :=
  Elkies28.KummerNorm.normRestrictedZMod2Module
    (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))

/-- The Kummer image, viewed as an F2-subspace of the candidate. -/
noncomputable def kummerImage : Submodule (ZMod 2) NormSel :=
  AddSubgroup.toZModSubmodule 2 (LinearMap.range normMu.toIntLinearMap).toAddSubgroup

end
end Elkies28.E28Norm


namespace Elkies28.DerivativeWitness

noncomputable section

variable {K R : Type*} [Field K] [CharZero K]
  [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]
  [hf : Fact (Irreducible W.f)]

local instance preferredSeparable : Algebra.IsSeparable K
    (AdjoinRoot ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X])) :=
  AdjoinRoot.isSeparable_of_separable W.separable_f
    (Elkies28.NormalFactor.factor W hf.out)

local instance preferredDedekind : IsDedekindDomain
    (W.ringOfIntegersFactor R (Elkies28.NormalFactor.factor W hf.out)) :=
  W.isDedekindDomain_ringOfIntegersFactor R (Elkies28.NormalFactor.factor W hf.out)

variable [IsFractionRing (W.ringOfIntegersFactor R (Elkies28.NormalFactor.factor W hf.out))
  (AdjoinRoot W.f)]

variable [IsFractionRing (W.ringOfIntegersFactor R (Elkies28.NormalFactor.factor W hf.out))
  (AdjoinRoot ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X]))]

local instance preferredNormModule (S : Set (HeightOneSpectrum R)) : Module (ZMod 2)
    (Additive (Elkies28.NormalFactor.FactorNormRestrictedSelmer W S
      (Elkies28.NormalFactor.factor W hf.out))) :=
  Elkies28.NormalFactor.factorNormRestrictedZMod2Module W S
    (Elkies28.NormalFactor.factor W hf.out)

/-- The derivative of the pinned two-division polynomial at its root. -/
noncomputable def derivRoot : AdjoinRoot W.f :=
  3 * AdjoinRoot.root W.f ^ 2 +
    2 * algebraMap K (AdjoinRoot W.f) W.a₂ * AdjoinRoot.root W.f +
      algebraMap K (AdjoinRoot W.f) W.a₄

lemma norm_derivRoot : Algebra.norm K (derivRoot W) = -W.f.discr := by
  letI : Module.Finite K (AdjoinRoot W.f) := (AdjoinRoot.powerBasis W.f_ne_zero).finite
  letI : Algebra.IsSeparable K (AdjoinRoot W.f) :=
    AdjoinRoot.isSeparable_of_separable W.separable_f
      (Elkies28.NormalFactor.factor W hf.out)
  have hd := AdjoinRoot.discr_powerBasis_eq_discr W.monic_f
    (show W.f.derivative.natDegree = W.f.natDegree - 1 by
      rw [W.natDegree_f, W.natDegree_derivative_f (by norm_num : (3 : K) ≠ 0)])
  have hn := Algebra.discr_powerBasis_eq_norm K (AdjoinRoot.powerBasis W.f_ne_zero)
  have hmin : minpoly K (AdjoinRoot.root W.f) = W.f :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic W.monic_f
  have hderiv : (aeval (AdjoinRoot.root W.f)) W.f.derivative = derivRoot W := by
    rw [W.derivative_f]
    simp only [Polynomial.aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C,
      eval₂_X, AdjoinRoot.algebraMap_eq, derivRoot]
    have h3 : (AdjoinRoot.of W.f) (3 : K) = (3 : AdjoinRoot W.f) := by
      exact map_natCast (AdjoinRoot.of W.f) 3
    have h2 : (AdjoinRoot.of W.f) (2 : K) = (2 : AdjoinRoot W.f) := by
      exact map_natCast (AdjoinRoot.of W.f) 2
    rw [h3, map_mul, h2]
  have hfin : Module.finrank K (AdjoinRoot W.f) = 3 := by
    rw [PowerBasis.finrank, AdjoinRoot.powerBasis_dim W.f_ne_zero, W.natDegree_f]
  have hh : ((-1 : K) ^ 3) * Algebra.norm K (derivRoot W) = W.f.discr := by
    have hn' := hn.symm.trans hd
    simpa only [hfin, show (3 * (3 - 1) / 2) = 3 by norm_num,
      AdjoinRoot.powerBasis_gen, hmin, hderiv] using hn'
  linear_combination -hh

lemma derivRoot_ne_zero : derivRoot W ≠ 0 := by
  letI : Module.Finite K (AdjoinRoot W.f) := (AdjoinRoot.powerBasis W.f_ne_zero).finite
  intro hzero
  have hnorm := norm_derivRoot W
  rw [hzero, Algebra.norm_zero] at hnorm
  exact W.discr_f_ne_zero (neg_eq_zero.mp hnorm.symm)

lemma norm_disc_ne_zero : Algebra.norm K (derivRoot W) ≠ 0 := by
  rw [norm_derivRoot W]
  exact neg_ne_zero.mpr W.discr_f_ne_zero

/-- Dividing by the base norm normalizes the norm to a square. -/
noncomputable def normalizedDeriv : AdjoinRoot W.f :=
  derivRoot W / algebraMap K (AdjoinRoot W.f) (Algebra.norm K (derivRoot W))

lemma normalizedDeriv_ne_zero : normalizedDeriv W ≠ 0 := by
  rw [normalizedDeriv]
  apply div_ne_zero (derivRoot_ne_zero W)
  intro hc
  apply norm_disc_ne_zero W
  apply (algebraMap K (AdjoinRoot W.f)).injective
  simpa using hc

/-- The normalized derivative as a unit of the actual factor field. -/
noncomputable def normalizedDerivUnit : (AdjoinRoot W.f)ˣ :=
  Units.mk0 (normalizedDeriv W) (normalizedDeriv_ne_zero W)

lemma norm_normalizedDeriv :
    Algebra.norm K (normalizedDeriv W) = (Algebra.norm K (derivRoot W))⁻¹ ^ 2 := by
  letI : Module.Finite K (AdjoinRoot W.f) := (AdjoinRoot.powerBasis W.f_ne_zero).finite
  have hden : algebraMap K (AdjoinRoot W.f) (Algebra.norm K (derivRoot W)) ≠ 0 := by
    intro hc
    apply norm_disc_ne_zero W
    apply (algebraMap K (AdjoinRoot W.f)).injective
    simpa using hc
  have hmul : normalizedDeriv W *
      algebraMap K (AdjoinRoot W.f) (Algebra.norm K (derivRoot W)) = derivRoot W := by
    rw [normalizedDeriv, div_mul_cancel₀ _ hden]
  have h := congrArg (Algebra.norm K) hmul
  have hfin : Module.finrank K (AdjoinRoot W.f) = 3 := by
    rw [AdjoinRoot.finrank_eq_natDegree W.f_ne_zero, W.natDegree_f]
  rw [map_mul, Algebra.norm_algebraMap, hfin] at h
  have hc := norm_disc_ne_zero W
  calc
    Algebra.norm K (normalizedDeriv W) =
        Algebra.norm K (derivRoot W) / Algebra.norm K (derivRoot W) ^ 3 :=
      (eq_div_iff (pow_ne_zero 3 hc)).2 h
    _ = (Algebra.norm K (derivRoot W))⁻¹ ^ 2 := by
      field_simp

lemma normalizedDeriv_mem_normSquared :
    (QuotientGroup.mk (normalizedDerivUnit W) : Units.modPow (AdjoinRoot W.f) 2) ∈
      Elkies28.NormalFactor.FactorNormSquaredSelmer W
        (Elkies28.NormalFactor.factor W hf.out) := by
  rw [Elkies28.NormalFactor.FactorNormSquaredSelmer, MonoidHom.mem_ker,
    Units.modPow.map_mk]
  apply Units.modPow.mk_eq_one_iff_isSquare.mpr
  change IsSquare (Algebra.norm K (normalizedDeriv W))
  refine ⟨(Algebra.norm K (derivRoot W))⁻¹, ?_⟩
  rw [norm_normalizedDeriv W]
  ring

lemma normalizedDeriv_closed {S : Set (HeightOneSpectrum R)}
    (hS : ∀ v ∉ S, W.IsIntegralAt (v.valuation K))
    (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1) :
    (QuotientGroup.mk (normalizedDerivUnit W) : Units.modPow (AdjoinRoot W.f) 2) ∈
      W.selmerGroupFactor R S (Elkies28.NormalFactor.factor W hf.out) := by
  rw [W.mem_selmerGroupFactor_unit_iff R S (Elkies28.NormalFactor.factor W hf.out)]
  intro w hw
  have hv := W.under_notMem_of_notMem_primesAbove R
    (Elkies28.NormalFactor.factor W hf.out) hw
  apply w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1)
  change w.valuation (AdjoinRoot
    ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X]))
      (normalizedDeriv W) = w.valuation _ 1 ^ 2
  have hd : w.valuation (AdjoinRoot
      ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X])) (derivRoot W) = 1 := by
    exact W.valuation_deriv_root_eq_one R
      (Elkies28.NormalFactor.factor W hf.out) (hS _ hv) (hSd _ hv)
  rw [normalizedDeriv, map_div₀, hd]
  have hc : w.valuation (AdjoinRoot
      ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X]))
      (algebraMap K (AdjoinRoot
        ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X]))
        (Algebra.norm K (derivRoot W))) = 1 := by
    rw [norm_derivRoot W, map_neg, Valuation.map_neg]
    rw [← W.valuation_algebraMap_eq R
      (Elkies28.NormalFactor.factor W hf.out) w W.f.discr, hSd _ hv, one_pow]
  rw [hc]
  simp

/-- The normalized derivative class in the actual norm-restricted preferred factor. -/
noncomputable def factorClass {S : Set (HeightOneSpectrum R)}
    (hS : ∀ v ∉ S, W.IsIntegralAt (v.valuation K))
    (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1) :
    Elkies28.NormalFactor.FactorNormRestrictedSelmer W S
      (Elkies28.NormalFactor.factor W hf.out) :=
  ⟨QuotientGroup.mk (normalizedDerivUnit W),
    normalizedDeriv_mem_normSquared W, normalizedDeriv_closed W hS hSd⟩

/-- A single on-S valuation as an F2-linear functional on the factor group. -/
noncomputable def factorValuation {S : Set (HeightOneSpectrum R)}
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R
      (Elkies28.NormalFactor.factor W hf.out))) :
    letI : Module (ZMod 2)
      (Additive (Elkies28.NormalFactor.FactorNormRestrictedSelmer W S
        (Elkies28.NormalFactor.factor W hf.out))) :=
      Elkies28.NormalFactor.factorNormRestrictedZMod2Module W S
        (Elkies28.NormalFactor.factor W hf.out)
    Additive (Elkies28.NormalFactor.FactorNormRestrictedSelmer W S
      (Elkies28.NormalFactor.factor W hf.out)) →ₗ[ZMod 2] ZMod 2 :=
  letI : Module (ZMod 2)
    (Additive (Elkies28.NormalFactor.FactorNormRestrictedSelmer W S
      (Elkies28.NormalFactor.factor W hf.out))) :=
    Elkies28.NormalFactor.factorNormRestrictedZMod2Module W S
      (Elkies28.NormalFactor.factor W hf.out)
  AddMonoidHom.toZModLinearMap 2
  { toFun := fun x => (Multiplicative.toAdd
      (w.valuationOfNeZeroMod 2 ((Additive.toMul x).1) : Multiplicative (ZMod 2)) : ZMod 2)
    map_zero' := by simp
    map_add' := by
      intro x y
      change (Multiplicative.toAdd (w.valuationOfNeZeroMod 2
        (((Additive.toMul x).1 * (Additive.toMul y).1)) : Multiplicative (ZMod 2)) : ZMod 2) = _
      rw [map_mul]
      rfl }

/-- A simple normalized-derivative pole certifies that this actual factor
valuation functional is nonzero. -/
lemma factorValuation_ne_zero {S : Set (HeightOneSpectrum R)}
    (hS : ∀ v ∉ S, W.IsIntegralAt (v.valuation K))
    (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R (Elkies28.NormalFactor.factor W hf.out)))
    (hw : w.valuationOfNeZero (normalizedDerivUnit W) = Multiplicative.ofAdd 1) :
    factorValuation W (S := S) w ≠ 0 := by
  intro hzero
  have h := LinearMap.congr_fun hzero (Additive.ofMul (factorClass W hS hSd))
  change (Multiplicative.toAdd
    (w.valuationOfNeZeroMod 2 (QuotientGroup.mk (normalizedDerivUnit W))
      : Multiplicative (ZMod 2)) : ZMod 2) = 0 at h
  rw [HeightOneSpectrum.valuationOfNeZeroMod_mk, hw] at h
  norm_num at h

#print axioms Elkies28.DerivativeWitness.norm_derivRoot
#print axioms Elkies28.DerivativeWitness.normalizedDeriv_ne_zero
#print axioms Elkies28.DerivativeWitness.normalizedDeriv_mem_normSquared
#print axioms Elkies28.DerivativeWitness.normalizedDeriv_closed
#print axioms Elkies28.DerivativeWitness.factorClass
#print axioms Elkies28.DerivativeWitness.factorValuation_ne_zero

end

end Elkies28.DerivativeWitness

namespace Elkies28.RealDescent

/-- The sign of a nonzero real number, valued in the two-element group. -/
noncomputable def signUnit : ℝˣ →* Multiplicative (ZMod 2) where
  toFun u := if 0 < (u : ℝ) then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' u v := by
    by_cases hu : 0 < (u : ℝ) <;> by_cases hv : 0 < (v : ℝ)
    · have h : 0 < ((u * v : ℝˣ) : ℝ) := by exact mul_pos hu hv
      simp [hu, hv, h]
    · have hv' : (v : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hv) v.ne_zero
      have h : ((u * v : ℝˣ) : ℝ) < 0 := mul_neg_of_pos_of_neg hu hv'
      change (u : ℝ) * (v : ℝ) < 0 at h
      simp only [Units.val_mul, hu, hv, ↓reduceIte]
      rw [if_neg h.not_gt]
      simp
    · have hu' : (u : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hu) u.ne_zero
      have h : ((u * v : ℝˣ) : ℝ) < 0 := mul_neg_of_neg_of_pos hu' hv
      change (u : ℝ) * (v : ℝ) < 0 at h
      simp only [Units.val_mul, hu, hv, ↓reduceIte]
      rw [if_neg h.not_gt]
      simp
    · have hu' : (u : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hu) u.ne_zero
      have hv' : (v : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hv) v.ne_zero
      have h : 0 < ((u * v : ℝˣ) : ℝ) := mul_pos_of_neg_of_neg hu' hv'
      change 0 < (u : ℝ) * (v : ℝ) at h
      simp only [Units.val_mul, hu, hv, ↓reduceIte]
      rw [if_pos h]
      apply Multiplicative.toAdd.injective
      decide

/-- Any character into the two-element group descends to square classes. -/
noncomputable def squareCharacter {K : Type*} [Field K]
    (χ : Kˣ →* Multiplicative (ZMod 2)) : Units.modPow K 2 →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift _ χ (by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, pow_two]
    change (Multiplicative.toAdd (χ u)) + (Multiplicative.toAdd (χ u)) = 0
    exact (show ∀ z : ZMod 2, z + z = 0 from by decide) _)

/-- The sign character attached to a real embedding of a field. -/
noncomputable def embeddingSign {K : Type*} [Field K] (σ : K →+* ℝ) :
    Units.modPow K 2 →* Multiplicative (ZMod 2) :=
  squareCharacter (signUnit.comp (Units.map σ.toMonoidHom))

@[simp] lemma embeddingSign_mk {K : Type*} [Field K] (σ : K →+* ℝ) (u : Kˣ) :
    embeddingSign σ (QuotientGroup.mk u) = signUnit (Units.map σ.toMonoidHom u) := rfl

end Elkies28.RealDescent

namespace Elkies28.RealDescent

open Elkies28.DerivativeWitness

noncomputable section ThreeRoots

/-- The real embedding of a root field determined by a real root of its defining polynomial. -/
noncomputable def rootEmb (f : ℚ[X]) (r : ℝ)
    (hr : f.eval₂ (algebraMap ℚ ℝ) r = 0) : AdjoinRoot f →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) r hr

@[simp] lemma rootEmb_root (f : ℚ[X]) (r : ℝ)
    (hr : f.eval₂ (algebraMap ℚ ℝ) r = 0) :
    rootEmb f r hr (AdjoinRoot.root f) = r :=
  AdjoinRoot.lift_root hr

/-- Ordered real roots of a cubic determine its evaluation factorization over `ℝ`. -/
lemma eval_eq_three_factors {f : ℚ[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : f.eval₂ (algebraMap ℚ ℝ) r₁ = 0)
    (h₂ : f.eval₂ (algebraMap ℚ ℝ) r₂ = 0)
    (h₃ : f.eval₂ (algebraMap ℚ ℝ) r₃ = 0) (x : ℝ) :
    f.eval₂ (algebraMap ℚ ℝ) x = (x - r₁) * (x - r₂) * (x - r₃) := by
  classical
  let p := f.map (algebraMap ℚ ℝ)
  let S : Finset ℝ := {r₁, r₂, r₃}
  have hn13 : r₁ ≠ r₃ := by linarith
  have hcard : S.card = 3 := by
    simp [S, h₁₂.ne, h₂₃.ne, hn13, h₁₂.ne', h₂₃.ne', hn13.symm]
  have hp0 : p ≠ 0 := (hf.map (algebraMap ℚ ℝ)).ne_zero
  have hpdeg : p.natDegree = 3 := by simpa [p] using hdeg
  have hroots : p.roots = S.val := by
    apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₁
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₂
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₃
    · omega
    · exact hp0
  have hs : p.Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots, hpdeg]
    change S.card = 3
    exact hcard
  have he := hs.eval_eq_prod_roots_of_monic (hf.map (algebraMap ℚ ℝ)) x
  rw [hroots] at he
  simpa [p, S, Polynomial.eval₂_eq_eval_map, h₁₂.ne, h₂₃.ne, hn13,
    h₁₂.ne', h₂₃.ne', hn13.symm, mul_assoc] using he

/-- The square of the derivative has the alternating signs forced by three ordered roots. -/
lemma derivative_signs_at_three_roots {f : ℚ[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : f.eval₂ (algebraMap ℚ ℝ) r₁ = 0)
    (h₂ : f.eval₂ (algebraMap ℚ ℝ) r₂ = 0)
    (h₃ : f.eval₂ (algebraMap ℚ ℝ) r₃ = 0) :
    f.derivative.eval₂ (algebraMap ℚ ℝ) r₂ < 0 ∧
      0 < f.derivative.eval₂ (algebraMap ℚ ℝ) r₃ := by
  classical
  let p := f.map (algebraMap ℚ ℝ)
  let S : Finset ℝ := {r₁, r₂, r₃}
  have hn13 : r₁ ≠ r₃ := by linarith
  have hcard : S.card = 3 := by
    simp [S, h₁₂.ne, h₂₃.ne, hn13, h₁₂.ne', h₂₃.ne', hn13.symm]
  have hp0 : p ≠ 0 := (hf.map (algebraMap ℚ ℝ)).ne_zero
  have hpdeg : p.natDegree = 3 := by simpa [p] using hdeg
  have hroots : p.roots = S.val := by
    apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₁
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₂
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₃
    · omega
    · exact hp0
  have hs : p.Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots, hpdeg]
    change S.card = 3
    exact hcard
  have hmem₂ : r₂ ∈ p.roots := by rw [hroots]; simp [S]
  have hmem₃ : r₃ ∈ p.roots := by rw [hroots]; simp [S]
  have hd₂ := hs.eval_root_derivative (hf.map (algebraMap ℚ ℝ)) hmem₂
  have hd₃ := hs.eval_root_derivative (hf.map (algebraMap ℚ ℝ)) hmem₃
  rw [hroots] at hd₂ hd₃
  have he₂ : p.derivative.eval r₂ = (r₂ - r₁) * (r₂ - r₃) := by
    simpa [S, h₁₂.ne, h₂₃.ne, hn13, h₁₂.ne', h₂₃.ne', hn13.symm] using hd₂
  have he₃ : p.derivative.eval r₃ = (r₃ - r₁) * (r₃ - r₂) := by
    simpa [S, h₁₂.ne, h₂₃.ne, hn13, h₁₂.ne', h₂₃.ne', hn13.symm] using hd₃
  constructor
  · rw [Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map]
    change p.derivative.eval r₂ < 0
    rw [he₂]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map]
    change 0 < p.derivative.eval r₃
    rw [he₃]
    exact mul_pos (by linarith) (by linarith)

end ThreeRoots

end Elkies28.RealDescent

namespace Elkies28.RealDescent

open Elkies28.DerivativeWitness

/-- Three ordered real roots of the actual normalized Elkies right-hand-side cubic,
transported from the pinned K28 root brackets by the genuine affine change of coordinates. -/
theorem e28_three_real_roots :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) r₁ = 0 ∧
      ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) r₂ = 0 ∧
      ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) r₃ = 0 := by
  obtain ⟨t₁, t₂, t₃, h₁₂, h₂₃, h₁, h₂, h₃⟩ := K28Cubic.hR_three_roots
  have hr (t : ℝ) (ht : K28Cubic.hR.eval t = 0) :
      ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) ((1 - 3 * t) / 4) = 0 := by
    change K28NormForm.cubicX.eval₂ (algebraMap ℚ ℝ) ((1 - 3 * t) / 4) = 0
    apply K28NormForm.isRoot_cubicX
    rw [← K28NormForm.eval₂_hQ_eq]
    exact K28TotallyReal.eval₂_hQ_eq_zero ht
  refine ⟨(1 - 3 * t₃) / 4, (1 - 3 * t₂) / 4, (1 - 3 * t₁) / 4,
    by nlinarith, by nlinarith, hr t₃ h₃, hr t₂ h₂, hr t₁ h₁⟩

@[simp] lemma rootEmb_derivRoot (W : Affine ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    [Fact (Irreducible W.f)] (r : ℝ) (hr : W.f.eval₂ (algebraMap ℚ ℝ) r = 0) :
    rootEmb W.f r hr (derivRoot W) = W.f.derivative.eval₂ (algebraMap ℚ ℝ) r := by
  simp [rootEmb, derivRoot, WeierstrassCurve.Affine.derivative_f,
    WeierstrassCurve.Affine.eval_f, AdjoinRoot.lift_root, map_ofNat]
  ring

/-- If `r₂ < r₃` are the middle and largest roots of a monic cubic with a third
smaller real root, every rational point on `y²=f(x)` has `(x-r₂)(x-r₃)>0`. -/
lemma point_pair_pos {f : ℚ[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : f.eval₂ (algebraMap ℚ ℝ) r₁ = 0)
    (h₂ : f.eval₂ (algebraMap ℚ ℝ) r₂ = 0)
    (h₃ : f.eval₂ (algebraMap ℚ ℝ) r₃ = 0)
    {x y : ℚ} (hxy : f.eval x = y ^ 2) (hx : f.eval x ≠ 0) :
    0 < ((x : ℝ) - r₂) * ((x : ℝ) - r₃) := by
  have hr₂ : (x : ℝ) ≠ r₂ := by
    intro he
    have hz : f.eval₂ (algebraMap ℚ ℝ) (x : ℝ) = 0 := by rw [he]; exact h₂
    apply hx
    apply (algebraMap ℚ ℝ).injective
    rw [map_zero, ← Polynomial.eval₂_at_apply]
    exact hz
  have hr₃ : (x : ℝ) ≠ r₃ := by
    intro he
    have hz : f.eval₂ (algebraMap ℚ ℝ) (x : ℝ) = 0 := by rw [he]; exact h₃
    apply hx
    apply (algebraMap ℚ ℝ).injective
    rw [map_zero, ← Polynomial.eval₂_at_apply]
    exact hz
  have hq : ((x : ℝ) - r₂) * ((x : ℝ) - r₃) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hr₂) (sub_ne_zero.mpr hr₃)
  by_contra hpos
  have hqlt : ((x : ℝ) - r₂) * ((x : ℝ) - r₃) < 0 :=
    lt_of_le_of_ne (le_of_not_gt hpos) hq
  have hxyR : f.eval₂ (algebraMap ℚ ℝ) (x : ℝ) = (y : ℝ) ^ 2 := by
    change f.eval₂ (algebraMap ℚ ℝ) (algebraMap ℚ ℝ x) = (y : ℝ) ^ 2
    rw [Polynomial.eval₂_at_apply, hxy, map_pow]
    norm_cast
  have hfac := eval_eq_three_factors hf hdeg h₁₂ h₂₃ h₁ h₂ h₃ (x : ℝ)
  rcases mul_neg_iff.mp hqlt with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hfa : f.eval₂ (algebraMap ℚ ℝ) (x : ℝ) < 0 := by
      rw [hfac, mul_assoc]
      exact mul_neg_of_pos_of_neg (by linarith) hqlt
    rw [hxyR] at hfa
    exact (not_lt_of_ge (sq_nonneg (y : ℝ))) hfa
  · linarith

end Elkies28.RealDescent

namespace Elkies28.RealDescent

open Elkies28.DerivativeWitness Elkies28.NormalFactor NumberField

/-- Product of the sign characters at two real embeddings. -/
noncomputable def embeddingPairSign {K : Type*} [Field K] (σ₂ σ₃ : K →+* ℝ) :
    Units.modPow K 2 →* Multiplicative (ZMod 2) :=
  squareCharacter (signUnit.comp ((Units.map σ₂.toMonoidHom) * (Units.map σ₃.toMonoidHom)))

@[simp] lemma embeddingPairSign_mk {K : Type*} [Field K] (σ₂ σ₃ : K →+* ℝ) (u : Kˣ) :
    embeddingPairSign σ₂ σ₃ (QuotientGroup.mk u) =
      (if 0 < σ₂ (u : K) * σ₃ (u : K) then 1 else Multiplicative.ofAdd 1) := by
  rfl

/-- The actual paired real sign functional on `NormSel`. -/
noncomputable def normSignFunctional
    [Fact (Irreducible ElkiesDescent.e28Normal.f)]
    (σ₂ σ₃ : AdjoinRoot ElkiesDescent.e28Normal.f →+* ℝ) :
    Elkies28.E28Norm.NormSel →ₗ[ZMod 2] ZMod 2 :=
  letI : Module (ZMod 2) Elkies28.E28Norm.NormSel :=
    Elkies28.KummerNorm.normRestrictedZMod2Module
      (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
  AddMonoidHom.toZModLinearMap 2
    (((embeddingPairSign (K := AdjoinRoot ElkiesDescent.e28Normal.f) σ₂ σ₃).comp
      (Subgroup.subtype
      (Elkies28.KummerNorm.NormRestrictedSelmer
        (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))))).toAdditive)

/-- The preferred projection fixes the normalized derivative. -/
lemma projFactor_normalizedDeriv (W : Affine ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    [hf : Fact (Irreducible W.f)] :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f (factor W hf.out) (normalizedDeriv W) =
      normalizedDeriv W := by
  refine AdjoinRoot.induction_on W.f
    (C := fun z => AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f (factor W hf.out) z = z)
    (normalizedDeriv W) ?_
  intro q
  rw [AdjoinRoot.projFactor_mk]

/-- The normalized derivative realized directly in the actual `NormSel`, rather
than merely in the one-factor interface. -/
noncomputable def derivativeNormClass : Elkies28.E28Norm.NormSel :=
  let W := ElkiesDescent.e28Normal
  let S := W.badPrimes (𝓞 ℚ)
  letI : Fact (Irreducible W.f) := ⟨Elkies28.E28Norm.e28Normal_f_irreducible⟩
  let p : W.f.Factors := factor W Elkies28.E28Norm.e28Normal_f_irreducible
  letI : IsDedekindDomain (W.ringOfIntegersFactor (𝓞 ℚ) p) :=
    W.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) p
  letI : IsFractionRing (W.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) := W.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) p
  ⟨QuotientGroup.mk (normalizedDerivUnit W), by
    refine ⟨?_, ?_⟩
    · exact normalizedDeriv_mem_normSquared W
    · change (QuotientGroup.mk (normalizedDerivUnit W) : Units.modPow W.A 2) ∈
        W.selmerGroupA (𝓞 ℚ) S
      rw [W.mem_selmerGroupA_iff]
      intro p
      have hp : p = factor W Elkies28.E28Norm.e28Normal_f_irreducible :=
        Subtype.ext (Polynomial.Factors.coe_eq Elkies28.E28Norm.e28Normal_f_irreducible
          W.monic_f p)
      subst p
      rw [AdjoinRoot.modPowEquivPiFactors_mk]
      have hmap : Units.map
          (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f
            (factor W Elkies28.E28Norm.e28Normal_f_irreducible)).toMonoidHom
          (normalizedDerivUnit W) = normalizedDerivUnit W := by
        apply Units.ext
        exact projFactor_normalizedDeriv W
      rw [hmap]
      change (QuotientGroup.mk (normalizedDerivUnit W) : Units.modPow (AdjoinRoot W.f) 2) ∈
        W.selmerGroupFactor (𝓞 ℚ) S (factor W Elkies28.E28Norm.e28Normal_f_irreducible)
      exact normalizedDeriv_closed W
        (fun _ hv => W.isIntegralAt_of_notMem_badPrimes (𝓞 ℚ) hv)
        (fun _ hv => W.valuation_discr_eq_one_of_notMem_badPrimes (𝓞 ℚ) hv)⟩

end Elkies28.RealDescent

namespace Elkies28.ScalarNormImage

open Elkies28.NormalFactor Elkies28.E28Norm NumberField

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

abbrev BasePrimes : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)

abbrev ExtensionPrimes : Set (HeightOneSpectrum
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)) :=
  FactorPrimesAbove ElkiesDescent.e28Normal BasePrimes e28Factor

abbrev FactorField := AdjoinRoot (e28Factor : Polynomial ℚ)

/-- Constants supported at the base bad primes are supported at its actual factor
primes above.  The proof uses the ramified valuation identity, not a prime count. -/
noncomputable def scalarSUnitMap : BasePrimes.unit ℚ →* ExtensionPrimes.unit FactorField where
  toFun x :=
    ⟨Units.map (algebraMap ℚ FactorField).toMonoidHom x.1, by
      intro w hw
      have hv : (w.under (𝓞 ℚ)).valuation ℚ (x.1 : ℚˣ) = 1 :=
        x.property _ (ElkiesDescent.e28Normal.under_notMem_of_notMem_primesAbove
          (𝓞 ℚ) e28Factor hw)
      change w.valuation FactorField (algebraMap ℚ FactorField ((x.1 : ℚˣ) : ℚ)) = 1
      have heq := ElkiesDescent.e28Normal.valuation_algebraMap_eq
        (𝓞 ℚ) e28Factor w ((x.1 : ℚˣ) : ℚ)
      rw [hv, one_pow] at heq
      exact heq.symm⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Units.map (algebraMap ℚ FactorField).toMonoidHom)
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul (Units.map (algebraMap ℚ FactorField).toMonoidHom) x.1 y.1

/-- The scalar map on S-unit square classes. -/
noncomputable def scalarSquareClassMap :
    Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes →*
      Elkies28.NormUnitClass.UnitSquareClasses (F := FactorField) ExtensionPrimes :=
  QuotientGroup.map _ _ scalarSUnitMap (by
    intro x hx
    change scalarSUnitMap x ∈ (powMonoidHom 2 :
      ExtensionPrimes.unit FactorField →* ExtensionPrimes.unit FactorField).range
    obtain ⟨y, rfl⟩ := hx
    refine ⟨scalarSUnitMap y, ?_⟩
    exact (map_pow scalarSUnitMap y 2).symm)

/-- The unique normalized factor is the original cubic polynomial. -/
theorem e28Factor_coe : (e28Factor : Polynomial ℚ) = ElkiesDescent.e28Normal.f :=
  Polynomial.Factors.coe_eq e28Normal_f_irreducible ElkiesDescent.e28Normal.monic_f e28Factor

/-- The actual factor field is cubic. -/
theorem finrank_factorField : Module.finrank ℚ FactorField = 3 := by
  rw [(AdjoinRoot.powerBasis e28Factor.irreducible.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, e28Factor_coe, ElkiesDescent.e28Normal.natDegree_f]

/-- The ordinary square class represented by a base S-unit. -/
noncomputable def baseUnitSquareToModPow :
    Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes →* Units.modPow ℚ 2 :=
  (selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := BasePrimes) (n := 2)).subtype.comp
    (sUnitModPowToSelmer ℚ BasePrimes 2)

/-- On base S-unit square classes, extension of constants followed by the actual
factor norm is the identity.  This is the cubic identity `N(c) = c^3`. -/
theorem unitNormClass_comp_scalarSquareClassMap :
    (Elkies28.NormUnitClass.unitNormClass
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).comp
        scalarSquareClassMap = baseUnitSquareToModPow := by
  apply MonoidHom.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | H u =>
    change Units.modPow.map (Algebra.norm ℚ) 2
      (QuotientGroup.mk ((scalarSUnitMap u).1 : FactorFieldˣ)) = QuotientGroup.mk u.1
    rw [Units.modPow.map_mk]
    apply (Units.modPow.mk_eq_mk_iff 2).mpr
    refine ⟨u.1⁻¹, ?_⟩
    have hnorm : Algebra.norm ℚ
        (algebraMap ℚ FactorField ((u.1 : ℚˣ) : ℚ)) = ((u.1 : ℚˣ) : ℚ) ^ 3 := by
      rw [Algebra.norm_algebraMap, finrank_factorField]
    have ha : Units.map (Algebra.norm ℚ)
        (Units.map (algebraMap ℚ FactorField).toMonoidHom u.1) = u.1 ^ 3 := by
      apply Units.ext
      simpa using hnorm
    change u.1 = Units.map (Algebra.norm ℚ)
      (Units.map (algebraMap ℚ FactorField).toMonoidHom u.1) * u.1⁻¹ ^ 2
    rw [ha]
    group

/-- The base S-unit square classes inject into the closed group, hence their
ordinary square-class map is injective. -/
theorem baseUnitSquareToModPow_injective : Function.Injective baseUnitSquareToModPow := by
  intro x y h
  apply BKClosed.injective_sUnitModPowToSelmer_two BasePrimes
  apply Subtype.ext
  exact h

/-- The base square classes as a subgroup of the actual norm range. -/
noncomputable def baseUnitToNormRange :
    Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes →*
      (Elkies28.NormUnitClass.unitNormClass
        (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range :=
  baseUnitSquareToModPow.codRestrict _ (fun x => by
    refine ⟨scalarSquareClassMap x, ?_⟩
    exact DFunLike.congr_fun unitNormClass_comp_scalarSquareClassMap x)

theorem baseUnitToNormRange_injective : Function.Injective baseUnitToNormRange := by
  intro x y h
  have hval := congrArg Subtype.val h
  change baseUnitSquareToModPow x = baseUnitSquareToModPow y at hval
  exact baseUnitSquareToModPow_injective hval

/-- The previous injection, viewed over the finite field with two elements. -/
noncomputable def baseUnitToNormRangeLinear :
    letI : Module (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
      Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
    letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.unitNormClass
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range) :=
      Elkies28.NormUnitClass.unitNormRangeZMod2Module
        (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes
    Additive (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes) →ₗ[ZMod 2]
      Additive (Elkies28.NormUnitClass.unitNormClass
        (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range := by
  letI : Module (ZMod 2) (Additive
    (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
    Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
  letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.unitNormClass
    (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range) :=
    Elkies28.NormUnitClass.unitNormRangeZMod2Module
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes
  exact baseUnitToNormRange.toAdditive.toZModLinearMap 2

theorem finrank_base_le_dimUnitNormRange :
    letI : Module (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
      Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
    Module.finrank (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) ≤
    Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes := by
  letI : Module (ZMod 2) (Additive
    (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
    Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
  letI : Module (ZMod 2) (Additive (Elkies28.NormUnitClass.unitNormClass
    (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range) :=
    Elkies28.NormUnitClass.unitNormRangeZMod2Module
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes
  letI : IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ :=
    NumberField.fg_units_integralClosure ℚ FactorField
  letI : Module.IsTorsionFree (𝓞 ℚ)
      (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
    ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ) e28Factor
  have hT : ExtensionPrimes.Finite := HeightOneSpectrum.primesAbove_finite (𝓞 ℚ)
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))
  letI : Finite (Elkies28.NormUnitClass.UnitSquareClasses (F := FactorField)
    ExtensionPrimes) := Elkies28.NormUnitClass.finite_unitSquareClasses ExtensionPrimes hT
  letI : Finite (Elkies28.NormUnitClass.unitNormClass
    (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range :=
    Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  change Module.finrank (ZMod 2) (Additive
    (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) ≤
    Module.finrank (ZMod 2) (Additive (Elkies28.NormUnitClass.unitNormClass
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes).range)
  apply LinearMap.finrank_le_finrank_of_injective (f := baseUnitToNormRangeLinear)
  intro x y h
  exact baseUnitToNormRange_injective h

/-- The negative base S-unit. -/
noncomputable def negOneBaseSUnit : BasePrimes.unit ℚ :=
  ⟨-1, by intro v hv; simp⟩

/-- Its class in the two-torsion submodule. -/
noncomputable def negOneBaseTorsion :
    Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ)) 2 := by
  refine ⟨Additive.ofMul negOneBaseSUnit, AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩
  have hsq : negOneBaseSUnit ^ 2 = 1 := by apply Subtype.ext; ext; simp [negOneBaseSUnit]
  simpa [pow_two, two_nsmul] using congrArg Additive.ofMul hsq

/-- For the rational numbers the two-torsion of every S-unit group is exactly
`{1,-1}`, independently of S. -/
theorem natCard_baseTorsion_two :
    Nat.card (Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ)) 2) = 2 := by
  letI : Finite (Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ)) 2) :=
    BKClosed.finite_torsion_two_sUnit ℚ BasePrimes
  have hne : negOneBaseTorsion ≠ 0 := by
    intro h
    have hh := congrArg (fun z : Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ)) 2 =>
      (((Additive.toMul z.1 : BasePrimes.unit ℚ) : ℚˣ) : ℚ)) h
    norm_num [negOneBaseTorsion, negOneBaseSUnit] at hh
  letI : Nontrivial (Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ)) 2) :=
    ⟨⟨negOneBaseTorsion, 0, hne⟩⟩
  exact le_antisymm (SelmerUnitClass.natCard_sUnit_torsion_two_le ℚ BasePrimes)
    Finite.one_lt_card

theorem units_rank_rat : NumberField.Units.rank ℚ = 0 := by
  simp [NumberField.Units.rank]

/-- With the actual base-set cardinality, the rational T-unit square classes are
13-dimensional.  The cardinality is an explicit premise, not an asserted count. -/
theorem finrank_baseUnitSquare (hcard : BasePrimes.ncard = 12) :
    letI : Module (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
      Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
    Module.finrank (ZMod 2) (Additive
      (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) = 13 := by
  letI : Module (ZMod 2) (Additive
    (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) :=
    Elkies28.NormUnitClass.unitSquareClassesZMod2Module BasePrimes
  have hS : BasePrimes.Finite := ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)
  letI : Finite (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes) :=
    Elkies28.NormUnitClass.finite_unitSquareClasses BasePrimes hS
  have hc := SelmerUnitClass.natCard_sUnit_quot_pow (K := ℚ) BasePrimes 2 hS
  have ht : Nat.card (Submodule.torsionBy ℤ (Additive (BasePrimes.unit ℚ))
      (((2 : ℕ) : ℤ))) = 2 := by simpa using natCard_baseTorsion_two
  rw [finrank_sUnit_of_numberField ℚ BasePrimes hS, units_rank_rat, zero_add,
    hcard, ht] at hc
  have hc2 : Nat.card (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes) =
      2 ^ Module.finrank (ZMod 2) (Additive
        (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) := by
    calc
      Nat.card (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes) =
          Nat.card (Additive (Elkies28.NormUnitClass.UnitSquareClasses
            (F := ℚ) BasePrimes)) := Nat.card_congr Additive.ofMul
      _ = 2 ^ Module.finrank (ZMod 2) (Additive
          (Elkies28.NormUnitClass.UnitSquareClasses (F := ℚ) BasePrimes)) := by
        simpa using Module.natCard_eq_pow_finrank (K := ZMod 2)
  apply Nat.pow_right_injective (a := 2) (by norm_num)
  dsimp only
  rw [← hc2, hc]
  norm_num [pow_succ]

/-- **The localized norm-image bound, modulo only the literal base-set count.**
The group and map are exactly those occurring in `NormUnitLocalized.lean`. -/
theorem thirteen_le_dimUnitNormRange (hcard : BasePrimes.ncard = 12) :
    13 ≤ Elkies28.NormUnitClass.dimUnitNormRange
      (factorNormMap ElkiesDescent.e28Normal e28Factor) ExtensionPrimes := by
  rw [← finrank_baseUnitSquare hcard]
  exact finrank_base_le_dimUnitNormRange

#print axioms Elkies28.ScalarNormImage.scalarSUnitMap
#print axioms Elkies28.ScalarNormImage.scalarSquareClassMap
#print axioms Elkies28.ScalarNormImage.finrank_factorField
#print axioms Elkies28.ScalarNormImage.unitNormClass_comp_scalarSquareClassMap
#print axioms Elkies28.ScalarNormImage.baseUnitToNormRange_injective
#print axioms Elkies28.ScalarNormImage.finrank_base_le_dimUnitNormRange
#print axioms Elkies28.ScalarNormImage.natCard_baseTorsion_two
#print axioms Elkies28.ScalarNormImage.finrank_baseUnitSquare
#print axioms Elkies28.ScalarNormImage.thirteen_le_dimUnitNormRange

end

end Elkies28.ScalarNormImage

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

/-- Only the literal upstairs 26-place count is left for the actual norm/unit
side of the estimate.  Its class term remains localized. -/
theorem dimNormSel_le_sixteen_add_localized_class_of_26_places
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26) :
    dimNormSel ≤ 16 + classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) :=
  dimNormSel_le_sixteen_add_localized_class_of_unit_data
    (dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_ncard
      Elkies28.FactorRingTransport.factorIntegersRingEquiv_K28 hcard)
    (Elkies28.ScalarNormImage.thirteen_le_dimUnitNormRange
      Elkies28.BadPrimePlaces.ncard_badPrimes)

/-- Only these two arithmetic inputs remain: literal 26 primes above, and
its localized class-rank at most 12. -/
theorem rank_elkies28_eq_28_of_26_places_and_localized_class
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 12) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  Elkies28.E28Norm.rank_elkies28_eq_28_of_dim_le_28 (by
    have hd := dimNormSel_le_sixteen_add_localized_class_of_26_places hcard
    omega)

#print axioms Elkies28.E28Norm.dimNormSel_le_sixteen_add_localized_class_of_26_places
#print axioms Elkies28.E28Norm.rank_elkies28_eq_28_of_26_places_and_localized_class

end

end Elkies28.E28Norm


namespace Elkies28.NormBoundary
open WeierstrassCurve IsDedekindDomain NumberField ElkiesDescent
theorem ker_normRestrictedMu :
    ∀ P : ElkiesDescent.e28Normal.Point,
      (Elkies28.KummerNorm.normRestrictedMu (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
          (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
          (fun _ hv => ElkiesDescent.e28Normal.isIntegralAt_of_notMem_badPrimes (𝓞 ℚ) hv)
          (fun _ hv => ElkiesDescent.e28Normal.valuation_discr_eq_one_of_notMem_badPrimes (𝓞 ℚ) hv)
          (fun x => K28NormForm.cubicX_no_rat_root x) P = 0) ↔
        ∃ Q : ElkiesDescent.e28Normal.Point, Q + Q = P := by
  intro P
  constructor
  · intro hP
    have hμ : ElkiesDescent.e28Normal.μ (.ofAdd P) = 1 := congrArg Subtype.val hP
    have hmem : Multiplicative.ofAdd P ∈
        (nsmulAddMonoidHom (α := ElkiesDescent.e28Normal.Point) 2).range.toSubgroup := by
      rw [← Affine.ker_μ_eq (W := ElkiesDescent.e28Normal)]
      exact hμ
    rw [Multiplicative.mem_toSubgroup, toAdd_ofAdd, AddMonoidHom.mem_range] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    exact ⟨Q, by simpa only [nsmulAddMonoidHom_apply, two_nsmul] using hQ⟩
  · rintro ⟨Q, hQ⟩
    have hμ : ElkiesDescent.e28Normal.μ (.ofAdd P) = 1 := by
      rw [← MonoidHom.mem_ker, Affine.ker_μ_eq (W := ElkiesDescent.e28Normal),
        Multiplicative.mem_toSubgroup, toAdd_ofAdd, AddMonoidHom.mem_range]
      exact ⟨Q, by simpa only [nsmulAddMonoidHom_apply, two_nsmul] using hQ⟩
    apply Subtype.ext
    exact hμ
end Elkies28.NormBoundary

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField SelmerUnitClass

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

/-- Variable-change transport of the independently proved trivial rational
2-torsion to the normalized model used by the descent map. -/
theorem e28Normal_no_two_torsion (P : ElkiesDescent.e28Normal.Point)
    (hP : (2 : ℕ) • P = 0) : P = 0 := by
  let e := WeierstrassCurve.Affine.Point.equivVariableChange
    (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ)
    (EllipticCurveRank.WeierstrassCurve.elkies28.toCharNeTwoNF)
  have he : (2 : ℕ) • e P = 0 := by
    rw [← map_nsmul, hP, map_zero]
  have hz : e P = 0 := Elkies28.elk28_no_two_torsion (e P) he
  exact e.injective (by simpa using hz)

/-- The normalized model has no nonzero 2-torsion submodule. -/
theorem torsionBy_two_eq_bot :
    Submodule.torsionBy ℤ ElkiesDescent.e28Normal.Point ((2 : ℕ) : ℤ) = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  rw [Submodule.mem_bot]
  apply e28Normal_no_two_torsion
  rw [← ofNat_smul_eq_nsmul ℤ 2]
  exact hP

/-- The kernel of the actual bounded Kummer map is exactly the subgroup of
-doubles. -/
theorem normMu_eq_zero_iff (P : ElkiesDescent.e28Normal.Point) :
    normMu P = 0 ↔ ∃ Q : ElkiesDescent.e28Normal.Point, Q + Q = P := by
  exact Elkies28.NormBoundary.ker_normRestrictedMu P

local instance : Module.Finite ℤ ElkiesDescent.e28Normal.Point :=
  Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField
      (W := ElkiesDescent.e28Normal))

local instance (p : ElkiesDescent.e28Normal.f.Factors) :
    Finite (ClassGroup (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)) :=
  NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))

local instance (p : ElkiesDescent.e28Normal.f.Factors) :
    IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
  NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))

local instance : Finite NormSel :=
  Elkies28.KummerNorm.finite_normRestricted
    (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))

/-- The kernel statement in the linear-map form used by the quotient/range
isomorphism. -/
theorem ker_normMu_toIntLinearMap :
    LinearMap.ker normMu.toIntLinearMap =
      LinearMap.range (LinearMap.lsmul ℤ ElkiesDescent.e28Normal.Point (2 : ℤ)) := by
  ext P
  change (normMu P = 0) ↔ ∃ Q : ElkiesDescent.e28Normal.Point, (2 : ℤ) • Q = P
  rw [normMu_eq_zero_iff]
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [ofNat_smul_eq_nsmul ℤ 2 Q, two_nsmul]
    exact hQ
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [ofNat_smul_eq_nsmul ℤ 2 Q, two_nsmul] at hQ
    exact hQ

/-- Exact cardinality of the Kummer image: since `E[2](ℚ)=0`, it is `2^rank`,
with no torsion factor. -/
theorem natCard_kummerImage :
    Nat.card kummerImage = 2 ^ Module.finrank ℤ ElkiesDescent.e28Normal.Point := by
  let φ := normMu.toIntLinearMap
  have hker : LinearMap.ker φ =
      LinearMap.range (LinearMap.lsmul ℤ ElkiesDescent.e28Normal.Point (2 : ℤ)) :=
    ker_normMu_toIntLinearMap
  have hker' : (LinearMap.lsmul ℤ ElkiesDescent.e28Normal.Point (2 : ℤ)).range.toAddSubgroup =
      (LinearMap.ker φ).toAddSubgroup :=
    congrArg (fun H : Submodule ℤ ElkiesDescent.e28Normal.Point => H.toAddSubgroup) hker.symm
  let e : ModN ElkiesDescent.e28Normal.Point 2 ≃+ (LinearMap.range φ) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker').trans φ.quotKerEquivRange.toAddEquiv
  calc
    Nat.card kummerImage = Nat.card (LinearMap.range φ) := rfl
    _ = Nat.card (ModN ElkiesDescent.e28Normal.Point 2) :=
      Nat.card_congr e.toEquiv.symm
    _ = 2 ^ Module.finrank ℤ ElkiesDescent.e28Normal.Point *
        Nat.card (Submodule.torsionBy ℤ ElkiesDescent.e28Normal.Point ((2 : ℕ) : ℤ)) :=
      ModN.natCard_modN
    _ = 2 ^ Module.finrank ℤ ElkiesDescent.e28Normal.Point := by
      rw [torsionBy_two_eq_bot]
      simp

/-- The actual global Kummer image has F2-dimension exactly equal to the
Mordell--Weil rank. -/
theorem finrank_kummerImage :
    finrank (ZMod 2) kummerImage = Module.finrank ℤ ElkiesDescent.e28Normal.Point := by
  have hc := natCard_kummerImage
  have hk : Nat.card kummerImage = 2 ^ finrank (ZMod 2) kummerImage := by
    simpa using Module.natCard_eq_pow_finrank (K := ZMod 2) (V := kummerImage)
  rw [hk] at hc
  exact Nat.pow_right_injective (a := 2) (by norm_num) hc

/-- **Actual rank-one closing criterion.**  One nonzero F2-functional on the
real candidate space which kills every Kummer image reduces a 29-dimensional
ambient estimate to the rank upper bound 28.  No lower bound is used here. -/
theorem rank_elkies28_le_28_of_dimNormSel_le_29_of_kummer_kill
    (hV : dimNormSel ≤ 29) (φ : NormSel →ₗ[ZMod 2] ZMod 2)
    (hφ : φ ≠ 0) (hkill : ∀ P, φ (normMu P) = 0) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 := by
  have hV' : finrank (ZMod 2) NormSel ≤ 29 := hV
  have hle : kummerImage ≤ φ.ker := by
    intro x hx
    change x ∈ LinearMap.range normMu.toIntLinearMap at hx
    rcases hx with ⟨P, rfl⟩
    exact LinearMap.mem_ker.mpr (hkill P)
  have hn : Module.finrank ℤ ElkiesDescent.e28Normal.Point ≤ 28 := by
    rw [← finrank_kummerImage]
    exact Elkies28.LocalNorm.finrank_le_28_of_dim_le_29_of_ne_zero_of_le_ker
      kummerImage φ hφ hle hV'
  have heq : Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point =
      Module.finrank ℤ ElkiesDescent.e28Normal.Point :=
    (WeierstrassCurve.Affine.Point.equivVariableChange
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ)
      EllipticCurveRank.WeierstrassCurve.elkies28.toCharNeTwoNF).toIntLinearEquiv.finrank_eq.symm
  exact heq.trans_le hn

/-- With the existing norm/unit calculation, the weaker localized-class bound
13 gives the required ambient estimate 29.  The additional input is precisely
one actual nonzero Kummer-killing functional. -/
theorem rank_elkies28_le_28_of_26_places_and_localized_class13_of_kummer_kill
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 13)
    (φ : NormSel →ₗ[ZMod 2] ZMod 2)
    (hφ : φ ≠ 0) (hkill : ∀ P, φ (normMu P) = 0) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 := by
  apply rank_elkies28_le_28_of_dimNormSel_le_29_of_kummer_kill _ φ hφ hkill
  have hd := dimNormSel_le_sixteen_add_localized_class_of_26_places hcard
  omega

/-- Equality form with the lower bound left as an explicit argument. -/
theorem rank_elkies28_eq_28_of_26_places_and_localized_class13_of_kummer_kill
    (hcard : (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26)
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 13)
    (φ : NormSel →ₗ[ZMod 2] ZMod 2)
    (hφ : φ ≠ 0) (hkill : ∀ P, φ (normMu P) = 0)
    (hlower : 28 ≤ Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point) :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  le_antisymm
    (rank_elkies28_le_28_of_26_places_and_localized_class13_of_kummer_kill
      hcard hg φ hφ hkill) hlower


end
end Elkies28.E28Norm
