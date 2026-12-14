import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import K28Audit.AxiomCheck

/-!
# Finite-field root coverage for the retained factor base

Soundness layer for the finite certificates used by route E3.  All finite
computations live in `ℕ` triples representing elements of
`(ZMod p)[X] / (X^3 - A X - C)`; the evaluator `P3` is the quotient map and
the lemmas below show that the certificate algorithms respect evaluation at a
root of `h = X^3 + A X + C`.

Three root-completeness certificates are proved:

* `root_unique_of_euler`: if `r` is a root of a cubic and the discriminant is
  a non-square (witnessed by `disc ^ ((p-1)/2) = -1`), then `r` is the unique
  root.
* `mem_threeRoots_of_roots`: three distinct roots exhaust all roots.
* `no_root_of_frobenius`: a Bezout/Frobenius identity for `X^p - X` modulo
  the cubic excludes all roots.
-/

open Polynomial

namespace Elkies28.RouteE

noncomputable section

/-- The cubic polynomial `X^3 + A X + C` over `ZMod p`, with integer
coefficients `A`, `C`. -/
def hEval (p : ℕ) (A C : ℤ) (x : ZMod p) : ZMod p :=
  x ^ 3 + (A : ZMod p) * x + (C : ZMod p)

/-- The discriminant `-4 A^3 - 27 C^2` of `X^3 + A X + C`. -/
def disc (A C : ℤ) : ℤ := -4 * A ^ 3 - 27 * C ^ 2

/-- A nonzero element whose `(p-1)/2`-th power is `-1` is not a square. -/
theorem not_isSquare_of_pow_half_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {d : ZMod p} (hd : d ^ (p / 2) = -1) : ¬ IsSquare d := by
  intro hs
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by norm_num
        _ = -1 + 1 := by rw [h]
        _ = 0 := by ring
    exact hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) (Fact.out : p.Prime).ne_one).1
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).1 h2)).symm
  have hneg0 : (-1 : ZMod p) ≠ 0 := by
    intro h
    have : (1 : ZMod p) = 0 := by linear_combination -h
    exact one_ne_zero this
  by_cases hd0 : d = 0
  · subst hd0
    have hp3 : 3 ≤ p := by
      have := (Fact.out : p.Prime).two_le
      omega
    have hpos : p / 2 ≠ 0 := by omega
    rw [zero_pow hpos] at hd
    exact hneg0 hd.symm
  · rw [ZMod.euler_criterion p hd0] at hs
    exact hneg (hs.symm.trans hd).symm

/-- The polynomial `c₀ + c₁ X + c₂ X²` with natural coefficients interpreted
in `ZMod p`. -/
def P3 (p : ℕ) (u : ℕ × ℕ × ℕ) : (ZMod p)[X] :=
  C (u.1 : ZMod p) + C (u.2.1 : ZMod p) * X + C (u.2.2 : ZMod p) * X ^ 2

@[simp] theorem eval_P3 {p : ℕ} (u : ℕ × ℕ × ℕ) (r : ZMod p) :
    eval r (P3 p u) = (u.1 : ZMod p) + (u.2.1 : ZMod p) * r + (u.2.2 : ZMod p) * r ^ 2 := by
  simp [P3, eval_add, eval_mul, eval_pow, eval_X]

/-- Multiplication in `ZMod p[X]/(X^3 - A X - C)`, using the reductions
`X^3 = A X + C` and `X^4 = A X^2 + C X` (with `A`, `C` natural
representatives of the coefficients of the modulus). -/
def mul3 (p A C : ℕ) (u v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let r0 := u.1 * v.1 % p
  let r1 := (u.1 * v.2.1 + u.2.1 * v.1) % p
  let r2 := (u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1) % p
  let r3 := (u.2.1 * v.2.2 + u.2.2 * v.2.1) % p
  let r4 := u.2.2 * v.2.2 % p
  ((r0 + C * r3) % p, (r1 + A * r3 + C * r4) % p, (r2 + A * r4) % p)

/-- Multiplication in the quotient ring is compatible with evaluation at a
root of `X^3 - A X - C`. -/
theorem eval_mul3 {p : ℕ} (A C : ℕ) (u v : ℕ × ℕ × ℕ) (r : ZMod p)
    (hr : r ^ 3 = (A : ZMod p) * r + (C : ZMod p)) :
    eval r (P3 p (mul3 p A C u v)) = eval r (P3 p u) * eval r (P3 p v) := by
  have hr4 : r ^ 4 = (A : ZMod p) * r ^ 2 + (C : ZMod p) * r := by
    calc r ^ 4 = r * r ^ 3 := by ring
      _ = r * ((A : ZMod p) * r + (C : ZMod p)) := by rw [hr]
      _ = (A : ZMod p) * r ^ 2 + (C : ZMod p) * r := by ring
  rcases u with ⟨u0, u1, u2⟩
  rcases v with ⟨v0, v1, v2⟩
  simp only [mul3, eval_P3, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  ring_nf
  rw [hr, hr4]
  ring

/-- Exponentiation in `ZMod p[X]/(X^3 - A X - C)` by binary powering. -/
def pow3Aux (p A C : ℕ) (base : ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, acc => acc
  | n + 1, acc =>
      if (n + 1) % 2 = 0 then
        pow3Aux p A C (mul3 p A C base base) ((n + 1) / 2) acc
      else
        pow3Aux p A C (mul3 p A C base base) ((n + 1) / 2) (mul3 p A C acc base)

/-- `base ^ n` in `ZMod p[X]/(X^3 - A X - C)`. -/
def pow3 (p A C : ℕ) (base : ℕ × ℕ × ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
  pow3Aux p A C base n (1, 0, 0)

theorem eval_pow3Aux {p : ℕ} (A C : ℕ) (r : ZMod p) (hr : r ^ 3 = (A : ZMod p) * r + (C : ZMod p)) :
    ∀ (n : ℕ) (base acc : ℕ × ℕ × ℕ),
      eval r (P3 p (pow3Aux p A C base n acc)) =
        eval r (P3 p acc) * (eval r (P3 p base)) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro base acc
    cases n with
    | zero => simp [pow3Aux]
    | succ m =>
      simp only [pow3Aux]
      split_ifs with hpar
      · rw [ih ((m + 1) / 2) (by omega) (mul3 p A C base base) acc,
          eval_mul3 A C base base r hr]
        have hB : (eval r (P3 p base) * eval r (P3 p base)) ^ ((m + 1) / 2) =
            (eval r (P3 p base)) ^ (m + 1) := by
          rw [← pow_two, ← pow_mul, show 2 * ((m + 1) / 2) = m + 1 by omega]
        rw [hB]
      · rw [ih ((m + 1) / 2) (by omega) (mul3 p A C base base) (mul3 p A C acc base),
          eval_mul3 A C base base r hr, eval_mul3 A C acc base r hr]
        have hB : (eval r (P3 p base) * eval r (P3 p base)) ^ ((m + 1) / 2) =
            (eval r (P3 p base)) ^ (2 * ((m + 1) / 2)) := by
          rw [← pow_two, ← pow_mul]
        have hpow : (eval r (P3 p base)) ^ (m + 1) =
            (eval r (P3 p base)) ^ (2 * ((m + 1) / 2)) * eval r (P3 p base) := by
          conv_lhs => rw [show m + 1 = 2 * ((m + 1) / 2) + 1 by omega, pow_succ]
        rw [hB, hpow]
        ring

theorem eval_pow3 {p : ℕ} (A C : ℕ) (base : ℕ × ℕ × ℕ) (r : ZMod p)
    (hr : r ^ 3 = (A : ZMod p) * r + (C : ZMod p)) (n : ℕ) :
    eval r (P3 p (pow3 p A C base n)) = (eval r (P3 p base)) ^ n := by
  rw [pow3, eval_pow3Aux A C r hr]
  simp [eval_P3]

/-- Reduction of the constant/linear part of `u - X` (used for `X^p - X`). -/
def subX (p : ℕ) (u : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (u.1, (u.2.1 + (p - 1)) % p, u.2.2)

theorem eval_subX {p : ℕ} (hp : 1 ≤ p) (u : ℕ × ℕ × ℕ) (r : ZMod p) :
    eval r (P3 p (subX p u)) = eval r (P3 p u) - r := by
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp, Nat.cast_one, ZMod.natCast_self, zero_sub]
  have h1 : (((u.2.1 + (p - 1)) % p : ℕ) : ZMod p) = (u.2.1 : ZMod p) + -1 := by
    rw [ZMod.natCast_mod, Nat.cast_add, hcast]
  simp only [subX, eval_P3]
  rw [h1]
  ring

/-- Scalar binary modular exponentiation. -/
def powModAux (p : ℕ) (base : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
      if (n + 1) % 2 = 0 then
        powModAux p (base * base % p) ((n + 1) / 2) acc
      else
        powModAux p (base * base % p) ((n + 1) / 2) (acc * base % p)

/-- `base ^ n mod p`. -/
def powMod (p : ℕ) (base n : ℕ) : ℕ :=
  powModAux p base n (1 % p)

theorem powModAux_cast {p : ℕ} :
    ∀ (n : ℕ) (base acc : ℕ),
      ((powModAux p base n acc : ℕ) : ZMod p) = (acc : ZMod p) * (base : ZMod p) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro base acc
    cases n with
    | zero => simp [powModAux]
    | succ m =>
      simp only [powModAux]
      split_ifs with hpar
      · rw [ih ((m + 1) / 2) (by omega) (base * base % p) acc,
          ZMod.natCast_mod, Nat.cast_mul]
        have hB : ((base : ZMod p) * (base : ZMod p)) ^ ((m + 1) / 2) =
            (base : ZMod p) ^ (m + 1) := by
          rw [← pow_two, ← pow_mul, show 2 * ((m + 1) / 2) = m + 1 by omega]
        rw [hB]
      · rw [ih ((m + 1) / 2) (by omega) (base * base % p) (acc * base % p),
          ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
        have hB : ((base : ZMod p) * (base : ZMod p)) ^ ((m + 1) / 2) =
            (base : ZMod p) ^ (2 * ((m + 1) / 2)) := by
          rw [← pow_two, ← pow_mul]
        have hpow : (base : ZMod p) ^ (m + 1) =
            (base : ZMod p) ^ (2 * ((m + 1) / 2)) * (base : ZMod p) := by
          conv_lhs => rw [show m + 1 = 2 * ((m + 1) / 2) + 1 by omega, pow_succ]
        rw [hB, hpow]
        ring

theorem powMod_cast {p : ℕ} (base n : ℕ) :
    ((powMod p base n : ℕ) : ZMod p) = (base : ZMod p) ^ n := by
  rw [powMod, powModAux_cast]
  simp [ZMod.natCast_mod]

/-- A checked no-root certificate: `S` is an inverse of `X^p - X` in the
quotient ring `ZMod p[X]/(X^3 - A X - C)`. -/
def frobCert (p A C : ℕ) (S : ℕ × ℕ × ℕ) : Prop :=
  mul3 p A C S (subX p (pow3 p A C (0, 1, 0) p)) = (1, 0, 0)

end

section Soundness

/-- If `r` is a root of a cubic whose discriminant is a non-square, witnessed
by an Euler-criterion exponent, then `r` is the unique root. -/
theorem root_unique_of_euler {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {A C : ℤ} {r : ZMod p}
    (hr : hEval p A C r = 0)
    (hdisc : ((disc A C : ℤ) : ZMod p) ^ (p / 2) = -1)
    {x : ZMod p} (hx : hEval p A C x = 0) : x = r := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff (ZMod p) p 3).1 h
    have hp3' : p = 3 := ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 3) (Fact.out : p.Prime).ne_one).1 hdvd).symm
    exact hp3 hp3'
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 h
    have hp2' : p = 2 := ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) (Fact.out : p.Prime).ne_one).1 hdvd).symm
    exact hp2 hp2'
  have hnot : ¬ IsSquare (((disc A C : ℤ) : ZMod p)) :=
    not_isSquare_of_pow_half_eq_neg_one hp2 hdisc
  have hr' : r ^ 3 + (A : ZMod p) * r + (C : ZMod p) = 0 := by
    simpa only [hEval] using hr
  have hdisc_id : ((disc A C : ℤ) : ZMod p) =
      (-3 * r ^ 2 - 4 * (A : ZMod p)) * (3 * r ^ 2 + (A : ZMod p)) ^ 2
        + 27 * (r ^ 3 + (A : ZMod p) * r - (C : ZMod p)) * (r ^ 3 + (A : ZMod p) * r + (C : ZMod p)) := by
    simp only [disc]
    push_cast
    ring
  have hdisc_sq : ((disc A C : ℤ) : ZMod p) =
      (-3 * r ^ 2 - 4 * (A : ZMod p)) * (3 * r ^ 2 + (A : ZMod p)) ^ 2 := by
    rw [hdisc_id]
    simp [hr']
  have key : (x - r) * (x ^ 2 + x * r + r ^ 2 + (A : ZMod p)) = 0 := by
    simp only [hEval] at hx hr
    linear_combination hx - hr
  rcases mul_eq_zero.1 key with hxr | hq
  · exact sub_eq_zero.1 hxr
  · have hsq : (2 * x + r) ^ 2 = -4 * (A : ZMod p) - 3 * r ^ 2 := by
      linear_combination 4 * hq
    have hnot' : ¬ IsSquare (-4 * (A : ZMod p) - 3 * r ^ 2) := by
      intro hs
      apply hnot
      rw [hdisc_sq]
      obtain ⟨y, hy⟩ := hs
      have hy' : -3 * r ^ 2 - 4 * (A : ZMod p) = y * y := by linear_combination hy
      exact ⟨y * (3 * r ^ 2 + (A : ZMod p)), by
        linear_combination (3 * r ^ 2 + (A : ZMod p)) ^ 2 * hy⟩
    by_cases hzero : 2 * x + r = 0
    · by_cases hr0 : r = 0
      · rw [hr0] at hzero
        have hx0 : x = 0 := by
          have : 2 * x = 0 := by simpa using hzero
          exact (mul_eq_zero.1 this).resolve_left h2
        exact hx0.trans hr0.symm
      · have h8 : 8 * (x ^ 3 + (A : ZMod p) * x + (C : ZMod p)) = 0 := by
          simp only [hEval] at hx
          rw [hx, mul_zero]
        have h8' : (-(r ^ 3) + (A : ZMod p) * (-r) * 4 + 8 * (C : ZMod p)) = 0 := by
          have h2x : 2 * x = -r := by linear_combination hzero
          have e : 8 * (x ^ 3 + (A : ZMod p) * x + (C : ZMod p)) =
              (2 * x) ^ 3 + 4 * (A : ZMod p) * (2 * x) + 8 * (C : ZMod p) := by ring
          rw [e, h2x] at h8
          linear_combination h8
        have hr8 : 8 * (r ^ 3 + (A : ZMod p) * r + (C : ZMod p)) = 0 := by
          simp only [hEval] at hr
          rw [hr, mul_zero]
        have h9 : 3 * r * (3 * r ^ 2 + 4 * (A : ZMod p)) = 0 := by
          linear_combination (-1) * h8' + hr8
        have h3r : 3 * r ≠ 0 := mul_ne_zero h3 hr0
        have hq0 : 3 * r ^ 2 + 4 * (A : ZMod p) = 0 := (mul_eq_zero.1 h9).resolve_left h3r
        exact absurd ⟨0, by linear_combination -hq0⟩ hnot'
    · exact absurd ⟨2 * x + r, by linear_combination -hsq⟩ hnot'

/-- Three distinct roots of a cubic exhaust all its roots. -/
theorem mem_threeRoots_of_roots {p : ℕ} [Fact p.Prime]
    {A C : ℤ} {t1 t2 t3 : ZMod p}
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (h1 : hEval p A C t1 = 0) (h2 : hEval p A C t2 = 0) (h3 : hEval p A C t3 = 0)
    {x : ZMod p} (hx : hEval p A C x = 0) :
    x = t1 ∨ x = t2 ∨ x = t3 := by
  let R : (ZMod p)[X] := (X - Polynomial.C t1) * (X - Polynomial.C t2) * (X - Polynomial.C t3)
  let H : (ZMod p)[X] := X ^ 3 + Polynomial.C (A : ZMod p) * X + Polynomial.C (C : ZMod p)
  have hReval : ∀ t : ZMod p, eval t R = (t - t1) * (t - t2) * (t - t3) := by
    intro t
    simp [R, eval_mul, eval_X, eval_C]
  have hH : ∀ t : ZMod p, eval t H = hEval p A C t := by
    intro t
    simp [H, hEval, eval_add, eval_mul, eval_pow, eval_X]
  have hD1 : eval t1 (R - H) = 0 := by
    rw [eval_sub, hH, hReval, h1]
    ring
  have hD2 : eval t2 (R - H) = 0 := by
    rw [eval_sub, hH, hReval, h2]
    ring
  have hD3 : eval t3 (R - H) = 0 := by
    rw [eval_sub, hH, hReval, h3]
    ring
  have hDdeg : natDegree (R - H) ≤ 2 := by
    have hD : R - H = Polynomial.C (-(t1 + t2 + t3)) * X ^ 2
        + Polynomial.C (t1 * t2 + t1 * t3 + t2 * t3 - (A : ZMod p)) * X
        + Polynomial.C (-(t1 * t2 * t3) - (C : ZMod p)) := by
      simp only [R, H]
      simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_sub]
      ring
    rw [hD]
    compute_degree!
  rcases eq_or_ne (R - H) 0 with hD0 | hD0
  · have hRH : R = H := sub_eq_zero.1 hD0
    have hxR : eval x R = 0 := by rw [hRH, hH]; exact hx
    rw [hReval, mul_eq_zero, mul_eq_zero] at hxR
    rcases hxR with (hx1 | hx2) | hx3
    · left; exact sub_eq_zero.1 hx1
    · right; left; exact sub_eq_zero.1 hx2
    · right; right; exact sub_eq_zero.1 hx3
  · exfalso
    let Z : Finset (ZMod p) := {t1, t2, t3}
    have hZcard : Z.card = 3 := by
      simp [Z, h12, h13, h23]
    have hZsub : Z.val ⊆ (R - H).roots := by
      intro t ht
      simp only [Z, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Polynomial.mem_roots hD0, Polynomial.IsRoot.def]
      rcases ht with rfl | rfl | rfl
      · exact hD1
      · exact hD2
      · exact hD3
    have hle := Polynomial.card_le_degree_of_subset_roots hZsub
    omega

/-- If `S` is a checked inverse of `X^p - X` in the quotient ring, then the
cubic `X^3 + A X + C` has no root in `ZMod p`. -/
theorem no_root_of_frobenius {p : ℕ} [Fact p.Prime] {a c : ℤ} {A C : ℕ}
    (hA : (A : ZMod p) = -((a : ℤ) : ZMod p))
    (hC : (C : ZMod p) = -((c : ℤ) : ZMod p))
    {S : ℕ × ℕ × ℕ} (hS : frobCert p A C S)
    {r : ZMod p} (hr : hEval p a c r = 0) : False := by
  have hroot : r ^ 3 = (A : ZMod p) * r + (C : ZMod p) := by
    simp only [hEval] at hr
    rw [hA, hC]
    linear_combination hr
  have hpow : eval r (P3 p (pow3 p A C (0, 1, 0) p)) = r ^ p := by
    rw [eval_pow3 A C (0, 1, 0) r hroot p]
    simp [eval_P3]
  have hcard : Nat.card (ZMod p) = p := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card p
  have hsub : eval r (P3 p (subX p (pow3 p A C (0, 1, 0) p))) = 0 := by
    rw [eval_subX (Fact.out : p.Prime).pos]
    have hpowcard : r ^ p = r := by
      have := FiniteField.pow_card r
      rwa [ZMod.card p] at this
    rw [hpow, hpowcard]
    ring
  have h1 : eval r (P3 p (mul3 p A C S (subX p (pow3 p A C (0, 1, 0) p)))) = 0 := by
    rw [eval_mul3 A C S _ r hroot, hsub, mul_zero]
  rw [hS] at h1
  simp [eval_P3] at h1

assert_axioms_only not_isSquare_of_pow_half_eq_neg_one
assert_axioms_only eval_mul3
assert_axioms_only eval_pow3
assert_axioms_only eval_subX
assert_axioms_only powMod_cast
assert_axioms_only root_unique_of_euler
assert_axioms_only mem_threeRoots_of_roots
assert_axioms_only no_root_of_frobenius

end Soundness

end Elkies28.RouteE
