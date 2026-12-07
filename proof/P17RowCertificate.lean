import P17Root8
import P17NormalizedSquare
import NormalizedSquare

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace SeventeenCertificate.SimpleRoot8

noncomputable section

open Elkies28.K28KummerWitnessData SeventeenCertificate.HenselBridge
open Elkies28.PositivityScout

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : v.asIdeal.LiesOver (Ideal.span {((17 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}))

/-- One finite Elkies28.IntermediatePrimes.delta-Hensel congruence certificate for a scaled integral factor. -/
structure P17Row where
  a : ℤ
  n : ℕ
  r : ℤ
  q : ℤ
  e : ℕ
  d : ℤ
  depth : ℕ

/-- All data checks are decidable integer/Nat arithmetic; no external value is trusted. -/
def P17Row.Valid (x : P17Row) : Prop :=
  (17 : ℤ) ∣ x.r - 8 ∧
  (17 : ℤ) ^ x.depth ∣
    x.r ^ 3 + Elkies28.IntermediatePrimes.deltaB * x.r ^ 2 + Elkies28.IntermediatePrimes.deltaA * x.r + Elkies28.IntermediatePrimes.deltaC ∧
  x.e + 1 ≤ x.depth ∧
  ¬(17 : ℤ) ∣ 3 * x.r ^ 2 + 2 * Elkies28.IntermediatePrimes.deltaB * x.r + Elkies28.IntermediatePrimes.deltaA ∧
  basisDen * (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k) +
      (-((x.n : ℤ) + 1)) * (basisC + basisB * x.r + x.r ^ 2) =
    17 ^ x.e * x.d + 17 ^ (x.e + 1) * x.q

instance (x : P17Row) : Decidable x.Valid := by
  unfold P17Row.Valid
  infer_instance

/-- Convert a finite Hensel lift into a congruence at the genuine `vTwo`. -/
theorem p17Row_mem (x : P17Row) (hx : x.Valid) :
    scaledFactor x.a x.n - (17 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K) ∈
      v.asIdeal ^ (x.e + 1) := by
  rcases hx with ⟨hr, hN, heN, hder, hF⟩
  have hetaN := eta_sub_mem_pow x.r x.depth
    (by rw [q_derivative_eval_arith]; exact hder) hr
    (by rw [q_eval_arith]; exact hN)

  have heta : Elkies28.IntermediatePrimes.delta - algebraMap ℤ (𝓞 K28Cubic.K) x.r ∈
      v.asIdeal ^ (x.e + 1) := Ideal.pow_le_pow_right heN hetaN
  have hp : (17 : 𝓞 K28Cubic.K) ∈ v.asIdeal :=
    p_mem_of_liesOver_ramification_one v 17 inferInstance ramification_one
  have hpow : ((17 : 𝓞 K28Cubic.K) ^ (x.e + 1)) * (x.q : 𝓞 K28Cubic.K) ∈
      v.asIdeal ^ (x.e + 1) :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp (x.e + 1))
  have hmul : algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
      (algebraMap ℤ (𝓞 K28Cubic.K) basisB + Elkies28.IntermediatePrimes.delta +
        algebraMap ℤ (𝓞 K28Cubic.K) x.r) *
      (Elkies28.IntermediatePrimes.delta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) ∈ v.asIdeal ^ (x.e + 1) :=
    Ideal.mul_mem_left _ _ heta
  have hsum := Ideal.add_mem (v.asIdeal ^ (x.e + 1)) hpow hmul
  have hi : basisDen * (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k) +
      (-((x.n : ℤ) + 1)) * (basisC + basisB * x.r + x.r ^ 2) - 17 ^ x.e * x.d =
        17 ^ (x.e + 1) * x.q := by rw [hF]; ring
  simp only [scaledFactor]
  have heq :
      algebraMap ℤ (𝓞 K28Cubic.K)
          (basisDen * (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k)) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
          (algebraMap ℤ (𝓞 K28Cubic.K) basisC +
            algebraMap ℤ (𝓞 K28Cubic.K) basisB * Elkies28.IntermediatePrimes.delta + Elkies28.IntermediatePrimes.delta ^ 2) -
        (17 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K) =
      (17 : 𝓞 K28Cubic.K) ^ (x.e + 1) * (x.q : 𝓞 K28Cubic.K) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
          (algebraMap ℤ (𝓞 K28Cubic.K) basisB + Elkies28.IntermediatePrimes.delta +
            algebraMap ℤ (𝓞 K28Cubic.K) x.r) *
          (Elkies28.IntermediatePrimes.delta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) := by
    calc
      _ = ((basisDen * (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k) +
          (-((x.n : ℤ) + 1)) * (basisC + basisB * x.r + x.r ^ 2) -
          17 ^ x.e * x.d : ℤ) : 𝓞 K28Cubic.K) +
          algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
            (algebraMap ℤ (𝓞 K28Cubic.K) basisB + Elkies28.IntermediatePrimes.delta +
              algebraMap ℤ (𝓞 K28Cubic.K) x.r) *
            (Elkies28.IntermediatePrimes.delta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) := by
        simp only [map_add, map_sub, map_mul, map_pow, algebraMap_int_eq, eq_intCast,
          Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow,
          Int.cast_ofNat]
        ring
      _ = _ := by
        congr 1
        exact_mod_cast hi
  rw [heq]
  exact hsum
