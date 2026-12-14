import RouteE.FiniteFieldCoverage
import K28Cubic

open Polynomial
namespace Elkies28.RouteE

noncomputable section

/-- Euler's criterion directly for the quadratic complement's discriminant. -/
theorem root_unique_of_qdisc_euler_test {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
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

/-- Reify a short modular-power computation as an Euler witness. -/
theorem euler_of_powMod_test {p : ℕ} [Fact p.Prime] (d : ℕ)
    (h : powMod p d (p / 2) = p - 1) : (d : ZMod p) ^ (p / 2) = -1 := by
  rw [← powMod_cast, h, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one,
    ZMod.natCast_self, zero_sub]

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19681) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

example {r : ZMod 23} (hr : hEval 23 K28Cubic.cubA K28Cubic.cubC r = 0) : False := by
  apply no_root_of_frobenius (p := 23) (a := K28Cubic.cubA) (c := K28Cubic.cubC)
    (A := 22) (C := 11) (S := (11, 19, 21))
    (by decide) (by decide) (by unfold frobCert; decide +kernel)
  exact hr

example : (-3 * (9 : ZMod 29) ^ 2 - 4 * (K28Cubic.cubA : ZMod 29)) ^ (29 / 2) = -1 := by
  have hq : (-3 * (9 : ZMod 29) ^ 2 - 4 * (K28Cubic.cubA : ZMod 29)) = (10 : ZMod 29) := by decide
  rw [hq]
  exact euler_of_powMod_test 10 (by decide +kernel)

example : (-3 * (8883 : ZMod 19681) ^ 2 - 4 * (K28Cubic.cubA : ZMod 19681)) ^ (19681 / 2) = -1 := by
  have hq : (-3 * (8883 : ZMod 19681) ^ 2 - 4 * (K28Cubic.cubA : ZMod 19681)) = (2202 : ZMod 19681) := by decide
  rw [hq]
  exact euler_of_powMod_test 2202 (by decide +kernel)

end
end Elkies28.RouteE
