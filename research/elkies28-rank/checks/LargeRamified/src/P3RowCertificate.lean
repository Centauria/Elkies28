import K28EvennessPrime3Root2
import LocalProductCertificate
import ListProductIdealCongruence

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.PositivityScout

noncomputable section

open Elkies28.K28KummerWitnessData Elkies28.K28Evenness Elkies28.K28Evenness.Prime3Root2

local instance : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod exponent_not_dvd).symm
    ⟨q.map (Int.castRingHom (ZMod 3)), q_mem⟩
  change P.1.LiesOver _
  exact P.2.2

local instance : v.asIdeal.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}))

lemma h_eval_arith (r : ℤ) : K28Cubic.h.eval r =
    r ^ 3 + K28Cubic.cubA * r + K28Cubic.cubC := by
  simp [K28Cubic.h]

lemma h_derivative_eval_arith (r : ℤ) : K28Cubic.h.derivative.eval r =
    3 * r ^ 2 + K28Cubic.cubA := by
  simp [K28Cubic.h, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow]

structure P3Row where
  a : ℤ
  n : ℕ
  r : ℤ
  q : ℤ
  e : ℕ
  d : ℤ
  depth : ℕ

def P3Row.Valid (x : P3Row) : Prop :=
  (3 : ℤ) ∣ x.r - 2 ∧
  (3 : ℤ) ^ x.depth ∣ x.r ^ 3 + K28Cubic.cubA * x.r + K28Cubic.cubC ∧
  x.e + 1 ≤ x.depth ∧
  ¬(3 : ℤ) ∣ 3 * x.r ^ 2 + K28Cubic.cubA ∧
  x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * (K28Cubic.k + x.r) =
    3 ^ x.e * x.d + 3 ^ (x.e + 1) * x.q

instance (x : P3Row) : Decidable x.Valid := by
  unfold P3Row.Valid
  infer_instance

/-- A per-factor normalized residue digit, checked from a finite Hensel lift. -/
theorem p3Row_mem (x : P3Row) (hx : x.Valid) :
    integralFactor x.a x.n - (3 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K) ∈
      v.asIdeal ^ (x.e + 1) := by
  rcases hx with ⟨hr, hN, heN, hder, hF⟩
  have hθN := Elkies28.K28HenselBridge.k28_theta_sub_mem_pow_of_int_pow_dvd
    v 3 x.r 2 x.depth v_ramification theta_sub_nine_mem
    (derivative_not_mem x.r (by rw [h_derivative_eval_arith]; exact hder)) hr
    (by rw [h_eval_arith]; exact hN)
  have hθ : K28PrimeThree.theta - algebraMap ℤ (𝓞 K28Cubic.K) x.r ∈
      v.asIdeal ^ (x.e + 1) := Ideal.pow_le_pow_right heN hθN
  have hp : (3 : 𝓞 K28Cubic.K) ∈ v.asIdeal :=
    p_mem_of_liesOver_ramification_one v 3 inferInstance v_ramification
  have hpow : ((3 : 𝓞 K28Cubic.K) ^ (x.e + 1)) * (x.q : 𝓞 K28Cubic.K) ∈
      v.asIdeal ^ (x.e + 1) :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp (x.e + 1))
  have hmul : algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
      (K28PrimeThree.theta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) ∈ v.asIdeal ^ (x.e + 1) :=
    Ideal.mul_mem_left _ _ hθ
  have hsum := Ideal.add_mem (v.asIdeal ^ (x.e + 1)) hpow hmul
  have hi : x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k +
      (-((x.n : ℤ) + 1)) * x.r - 3 ^ x.e * x.d = 3 ^ (x.e + 1) * x.q := by
    calc
      _ = (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * (K28Cubic.k + x.r)) - 3 ^ x.e * x.d := by ring
      _ = 3 ^ (x.e + 1) * x.q := by rw [hF]; ring
  rw [integralFactor_eq_linear]
  have heq :
      algebraMap ℤ (𝓞 K28Cubic.K) (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k) +
          algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) * K28PrimeThree.theta -
          (3 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K) =
        (3 : 𝓞 K28Cubic.K) ^ (x.e + 1) * (x.q : 𝓞 K28Cubic.K) +
          algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
            (K28PrimeThree.theta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) := by
    calc
      algebraMap ℤ (𝓞 K28Cubic.K) (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k) +
          algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) * K28PrimeThree.theta -
          (3 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K) =
        ((x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k +
          (-((x.n : ℤ) + 1)) * x.r - 3 ^ x.e * x.d : ℤ) : 𝓞 K28Cubic.K) +
          algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
            (K28PrimeThree.theta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) := by
        simp only [map_add, map_sub, map_mul, algebraMap_int_eq, eq_intCast,
          Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
        ring
      _ = (3 : 𝓞 K28Cubic.K) ^ (x.e + 1) * (x.q : 𝓞 K28Cubic.K) +
            algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
              (K28PrimeThree.theta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) := by
        congr 1
        exact_mod_cast hi
  rw [heq]
  exact hsum

end

end Elkies28.PositivityScout
