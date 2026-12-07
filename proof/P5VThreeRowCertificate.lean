import P5VThree
import NormalizedSquare
import P5AggregateSquare

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.FiveRepair.VThree

noncomputable section

open Elkies28.K28KummerWitnessData Elkies28.K28HenselBridge
open Elkies28.K28PrimeFive Elkies28.PositivityScout

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : v.asIdeal.LiesOver (Ideal.span {((5 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)}))

/-- One finite eta-Hensel congruence certificate for a scaled integral factor. -/
structure P5Row where
  a : ℤ
  n : ℕ
  r : ℤ
  q : ℤ
  e : ℕ
  d : ℤ
  depth : ℕ

/-- All data checks are decidable integer/Nat arithmetic; no external value is trusted. -/
def P5Row.Valid (x : P5Row) : Prop :=
  (5 : ℤ) ∣ x.r - 2 ∧
  (5 : ℤ) ^ x.depth ∣
    x.r ^ 3 + qA * x.r ^ 2 + qB * x.r + qC ∧
  x.e + 1 ≤ x.depth ∧
  ¬(5 : ℤ) ∣ 3 * x.r ^ 2 + 2 * qA * x.r + qB ∧
  basisDen * (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k) +
      (-((x.n : ℤ) + 1)) * (basisC + basisB * x.r + x.r ^ 2) =
    5 ^ x.e * x.d + 5 ^ (x.e + 1) * x.q

instance (x : P5Row) : Decidable x.Valid := by
  unfold P5Row.Valid
  infer_instance

/-- Convert a finite Hensel lift into a congruence at the genuine `vTwo`. -/
theorem p5Row_mem (x : P5Row) (hx : x.Valid) :
    scaledFactor x.a x.n - (5 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K) ∈
      v.asIdeal ^ (x.e + 1) := by
  rcases hx with ⟨hr, hN, heN, hder, hF⟩
  have hetaN := eta_sub_mem_pow x.r x.depth
    (by rw [q_derivative_eval_arith]; exact hder) hr
    (by rw [q_eval_arith]; exact hN)
  have heta : K28PrimeFive.eta - algebraMap ℤ (𝓞 K28Cubic.K) x.r ∈
      v.asIdeal ^ (x.e + 1) := Ideal.pow_le_pow_right heN hetaN
  have hp : (5 : 𝓞 K28Cubic.K) ∈ v.asIdeal :=
    p_mem_of_liesOver_ramification_one v 5 inferInstance v_ramification
  have hpow : ((5 : 𝓞 K28Cubic.K) ^ (x.e + 1)) * (x.q : 𝓞 K28Cubic.K) ∈
      v.asIdeal ^ (x.e + 1) :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp (x.e + 1))
  have hmul : algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
      (algebraMap ℤ (𝓞 K28Cubic.K) basisB + K28PrimeFive.eta +
        algebraMap ℤ (𝓞 K28Cubic.K) x.r) *
      (K28PrimeFive.eta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) ∈ v.asIdeal ^ (x.e + 1) :=
    Ideal.mul_mem_left _ _ heta
  have hsum := Ideal.add_mem (v.asIdeal ^ (x.e + 1)) hpow hmul
  have hi : basisDen * (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k) +
      (-((x.n : ℤ) + 1)) * (basisC + basisB * x.r + x.r ^ 2) - 5 ^ x.e * x.d =
        5 ^ (x.e + 1) * x.q := by rw [hF]; ring
  simp only [scaledFactor]
  have heq :
      algebraMap ℤ (𝓞 K28Cubic.K)
          (basisDen * (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k)) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
          (algebraMap ℤ (𝓞 K28Cubic.K) basisC +
            algebraMap ℤ (𝓞 K28Cubic.K) basisB * K28PrimeFive.eta + K28PrimeFive.eta ^ 2) -
        (5 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K) =
      (5 : 𝓞 K28Cubic.K) ^ (x.e + 1) * (x.q : 𝓞 K28Cubic.K) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
          (algebraMap ℤ (𝓞 K28Cubic.K) basisB + K28PrimeFive.eta +
            algebraMap ℤ (𝓞 K28Cubic.K) x.r) *
          (K28PrimeFive.eta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) := by
    calc
      _ = ((basisDen * (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k) +
          (-((x.n : ℤ) + 1)) * (basisC + basisB * x.r + x.r ^ 2) -
          5 ^ x.e * x.d : ℤ) : 𝓞 K28Cubic.K) +
          algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
            (algebraMap ℤ (𝓞 K28Cubic.K) basisB + K28PrimeFive.eta +
              algebraMap ℤ (𝓞 K28Cubic.K) x.r) *
            (K28PrimeFive.eta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) := by
        simp only [map_add, map_sub, map_mul, map_pow, algebraMap_int_eq, eq_intCast,
          Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow,
          Int.cast_ofNat]
        ring
      _ = _ := by
        congr 1
        exact_mod_cast hi
  rw [heq]
  exact hsum

#print axioms p5Row_mem

end

end Elkies28.FiveRepair.VThree
