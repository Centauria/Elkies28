import RouteE.Cert.Core
import K28Audit.AxiomCheck

/-!
# Shared finite-field helpers for generated Route E3 certificates

`no_root_of_frobenius` takes the inverse `U` of `X^p-X` modulo `h`, not the
reduced Frobenius remainder `s = X^p mod h`.  It checks the certificate by
`mul3 p A C U (subX p (pow3 ...)) = (1,0,0)`.  The one-root helper below uses
instead the discriminant of the quadratic complement, avoiding Frobenius
arithmetic.  These are proof-producing kernel checks, not external assertions.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.RouteE

noncomputable section

/-- Euler's criterion for the discriminant of the quadratic complement after
removing the root `r`. -/
theorem root_unique_of_qdisc_euler {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A C : ℤ} {r : ZMod p}
    (hr : hEval p A C r = 0)
    (hdisc : (-3 * r ^ 2 - 4 * (A : ZMod p)) ^ (p / 2) = -1)
    {x : ZMod p} (hx : hEval p A C x = 0) : x = r := by
  have hnot : ¬ IsSquare (-3 * r ^ 2 - 4 * (A : ZMod p)) :=
    not_isSquare_of_pow_half_eq_neg_one hp2 hdisc
  have key : (x - r) * (x ^ 2 + x * r + r ^ 2 + (A : ZMod p)) = 0 := by
    simp only [hEval] at hx hr
    linear_combination hx - hr
  rcases mul_eq_zero.1 key with hxr | hq
  · exact sub_eq_zero.1 hxr
  · exfalso
    apply hnot
    refine ⟨2 * x + r, ?_⟩
    have hsq : (2 * x + r) ^ 2 = -3 * r ^ 2 - 4 * (A : ZMod p) := by
      linear_combination 4 * hq
    linear_combination -hsq

/-- Reify a logarithmic-cost natural modular-power computation as an Euler
witness. -/
theorem euler_of_powMod {p : ℕ} [Fact p.Prime] (d : ℕ)
    (h : powMod p d (p / 2) = p - 1) : (d : ZMod p) ^ (p / 2) = -1 := by
  rw [← powMod_cast, h, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one,
    ZMod.natCast_self, zero_sub]

#print sig root_unique_of_qdisc_euler
#print sig euler_of_powMod
assert_axioms_only root_unique_of_qdisc_euler
assert_axioms_only euler_of_powMod

end
end Elkies28.RouteE
