import K28RamifiedTwoBridge
import K28KummerWitnessData

/-! Actual quadratic coordinates at the ramified dyadic prime of K28.
The integer `lift` approximates the other root, so `theta - lift` is a unit
here.  The resulting quadratic congruence is transported to the integral
uniformizer `delta`; no division by a rational nonunit is performed without
accounting for its valuation. -/

open Polynomial NumberField IsDedekindDomain WithZero
open Elkies28.K28PrimeThree (theta theta_coe)
open Elkies28.IntermediatePrimes
open Elkies28.K28KummerWitnessData

set_option maxRecDepth 10000

namespace Elkies28.RamifiedTwoRepair
noncomputable section

local notation "O" => 𝓞 K28Cubic.K
local notation "P" => ramifiedTwo.asIdeal
local notation "δ" => delta

private def lift : ℤ := 5961666
private def H : ℤ := deltaU - lift
private def D : ℤ := deltaV - K28Cubic.cubA - lift ^ 2
private def C0 : ℤ := 62522585125
private def L : ℤ := 34839865304818526138193663710140628091022542443380720
private def T : ℤ := H * C0

/-- The fixed odd scale used in each row congruence. -/
def dyadicScale : O := (H : O)

local instance : ramifiedTwo.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := ramifiedTwoOver.2.2

private theorem int_mem_iff (z : ℤ) : (z : O) ∈ P ↔ (2 : ℤ) ∣ z := by
  change algebraMap ℤ O z ∈ P ↔ _
  have hu : ramifiedTwo.asIdeal.under ℤ = Ideal.span {(2 : ℤ)} :=
    (Ideal.over_def ramifiedTwo.asIdeal (Ideal.span {(2 : ℤ)})).symm
  rw [← Ideal.mem_under ℤ P, hu, Ideal.mem_span_singleton]

private theorem one_not_mem : (1 : O) ∉ P :=
  fun h => ramifiedTwo.isPrime.ne_top ((Ideal.eq_top_iff_one P).mpr h)

theorem dyadicScale_ne_zero : dyadicScale ≠ 0 := by
  have hn : dyadicScale ∉ P := by
    exact (int_mem_iff H).not.mpr (by decide)
  exact fun h => hn (h ▸ (P).zero_mem)

theorem delta_mem_ramified : δ ∈ P := delta_mem ramifiedTwoOver

theorem two_mem_ramified_sq : (2 : O) ∈ P ^ 2 := by
  apply (ramifiedTwo.intValuation_le_pow_iff_mem _ _).mp
  rw [intValuation_two_ramified]
  rfl

theorem two_pow_mem_ramified (n : ℕ) : (2 : O) ^ n ∈ P ^ (2 * n) := by
  simpa only [pow_mul] using Ideal.pow_mem_pow two_mem_ramified_sq n

theorem cast_mem_of_two_pow_dvd (n : ℕ) (z : ℤ) (hz : (2 : ℤ) ^ n ∣ z) :
    (z : O) ∈ P ^ (2 * n) := by
  obtain ⟨q, hq⟩ := hz
  rw [hq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  exact Ideal.mul_mem_right (q : O) _ (two_pow_mem_ramified n)

private def Q : O := theta ^ 2 + (lift : O) * theta + ((K28Cubic.cubA + lift ^ 2 : ℤ) : O)

private theorem theta_cubic : theta ^ 3 + (K28Cubic.cubA : O) * theta + (K28Cubic.cubC : O) = 0 := by
  apply RingOfIntegers.coe_injective
  change (theta : K28Cubic.K) ^ 3 + (K28Cubic.cubA : K28Cubic.K) * (theta : K28Cubic.K) +
    (K28Cubic.cubC : K28Cubic.K) = 0
  exact Elkies28.K28PrimeThree.root_cubic

private theorem lift_product : (theta - (lift : O)) * Q =
    (- (lift ^ 3 + K28Cubic.cubA * lift + K28Cubic.cubC : ℤ) : O) := by
  unfold Q
  push_cast
  linear_combination theta_cubic

private theorem theta_sub_lift_not_mem : theta - (lift : O) ∉ P := by
  intro h
  have hl : (lift : O) ∈ P := (int_mem_iff _).mpr (by decide)
  have ht : theta ∈ P := by simpa only [sub_add_cancel] using (P).add_mem h hl
  have ht1 : theta + 1 ∈ P := by
    rw [ramifiedTwo_eq_secondTwo]
    exact K28KummerTwo.theta_add_one_mem_secondTwo
  exact one_not_mem (by simpa only [add_sub_cancel_left] using (P).sub_mem ht1 ht)

private theorem Q_mem : Q ∈ P ^ 46 := by
  have hp : (theta - (lift : O)) * Q ∈ P ^ 46 := by
    rw [lift_product]
    simpa only [Int.cast_neg] using
      cast_mem_of_two_pow_dvd 23 (-(lift ^ 3 + K28Cubic.cubA * lift + K28Cubic.cubC)) (by decide)
  have hv := (ramifiedTwo.intValuation_le_pow_iff_mem _ _).mpr hp
  rw [map_mul, HeightOneSpectrum.intValuation_eq_one_iff.mpr theta_sub_lift_not_mem, one_mul] at hv
  exact (ramifiedTwo.intValuation_le_pow_iff_mem _ _).mp hv

private theorem delta_exact : (K28Cubic.c1 : O) * δ =
    theta ^ 2 + (deltaU : O) * theta + (deltaV : O) := by
  apply RingOfIntegers.coe_injective
  change (K28Cubic.c1 : K28Cubic.K) * (δ : K28Cubic.K) =
    (theta : K28Cubic.K) ^ 2 + (deltaU : K28Cubic.K) * (theta : K28Cubic.K) + (deltaV : K28Cubic.K)
  rw [theta_coe, delta_coe]
  unfold deltaK
  have hc : (K28Cubic.c1 : K28Cubic.K) ≠ 0 := by norm_num [K28Cubic.c1]
  field_simp

private theorem delta_transform : (K28Cubic.c1 : O) * δ = Q + (H : O) * theta + (D : O) := by
  rw [delta_exact]
  unfold Q H D
  push_cast
  ring

private def QB : ℤ := (lift * H - 2 * D) * K28Cubic.c1
private def QC : ℤ := D ^ 2 - lift * H * D + (K28Cubic.cubA + lift ^ 2) * H ^ 2 -
  2 * K28Cubic.c1 ^ 2

private theorem delta_quadratic_identity : (K28Cubic.c1 : O) ^ 2 * (δ ^ 2 + 2) =
    Q * ((H : O) ^ 2 + Q + 2 * (H : O) * theta + (lift : O) * (H : O)) -
      (QB : O) * δ - (QC : O) := by
  calc
    _ = ((K28Cubic.c1 : O) * δ - (D : O)) ^ 2 +
        (lift : O) * (H : O) * ((K28Cubic.c1 : O) * δ - (D : O)) +
        (((K28Cubic.cubA + lift ^ 2 : ℤ) : O) * (H : O) ^ 2) - (QB : O) * δ - (QC : O) := by
      unfold QB QC
      push_cast
      ring
    _ = _ := by rw [delta_transform]; unfold Q; ring

private theorem intValuation_c1 : ramifiedTwo.intValuation (K28Cubic.c1 : O) = exp (-20 : ℤ) := by
  have heq : (K28Cubic.c1 : O) = (2 : O) ^ 10 * (C0 : O) := by
    exact_mod_cast (show K28Cubic.c1 = (2 : ℤ) ^ 10 * C0 by decide)
  rw [heq, map_mul, map_pow, intValuation_two_ramified,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr ((int_mem_iff C0).not.mpr (by decide)),
    mul_one, ← exp_nsmul]
  rfl

/-- The integral uniformizer obeys this quadratic relation at precision six. -/
theorem delta_quadratic_mem : δ ^ 2 + 2 ∈ P ^ 6 := by
  have hB : (QB : O) ∈ P ^ 46 := cast_mem_of_two_pow_dvd 23 _ (by decide)
  have hC : (QC : O) ∈ P ^ 46 := cast_mem_of_two_pow_dvd 23 _ (by decide)
  have hmem : (K28Cubic.c1 : O) ^ 2 * (δ ^ 2 + 2) ∈ P ^ 46 := by
    rw [delta_quadratic_identity]
    exact (P ^ 46).sub_mem ((P ^ 46).sub_mem (Ideal.mul_mem_right _ _ Q_mem)
      (Ideal.mul_mem_right _ _ hB)) hC
  have hv := (ramifiedTwo.intValuation_le_pow_iff_mem _ _).mpr hmem
  rw [map_mul, map_pow, intValuation_c1, ← exp_nsmul] at hv
  change exp (-40 : ℤ) * _ ≤ exp (-46 : ℤ) at hv
  have hh : exp (-40 : ℤ) * ramifiedTwo.intValuation (δ ^ 2 + 2) ≤
      exp (-40 : ℤ) * exp (-6 : ℤ) := by
    rw [← exp_add]
    exact hv
  exact (ramifiedTwo.intValuation_le_pow_iff_mem _ _).mp
    ((mul_le_mul_iff_right₀ (by exact exp_pos : 0 < exp (-40 : ℤ))).mp hh)

private theorem power_sub_power_mem (u w : O) (m d : ℕ)
    (hu : u ∈ P ^ m) (hw : w ∈ P ^ m) (huw : u - w ∈ P ^ (m + d)) (n : ℕ) :
    u ^ n - w ^ n ∈ P ^ (m * n + d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show u ^ n * u - w ^ n * w =
      u ^ n * (u - w) + (u ^ n - w ^ n) * w by ring]
    have h₁ := Ideal.mul_mem_mul (Ideal.pow_mem_pow hu n) huw
    have h₂ := Ideal.mul_mem_mul ih hw
    simp only [← pow_mul, ← pow_add] at h₁ h₂
    rw [show m * n + (m + d) = m * (n + 1) + d by ring] at h₁
    rw [show m * n + d + m = m * (n + 1) + d by ring] at h₂
    exact (P ^ (m * (n + 1) + d)).add_mem h₁ h₂

private theorem delta_twenty_sub_two_ten_mem : δ ^ 20 - (2 : O) ^ 10 ∈ P ^ 26 := by
  have hfour : (4 : O) ∈ P ^ 4 := by
    simpa only [show (2 : O) ^ 2 = 4 by norm_num] using two_pow_mem_ramified 2
  have hminus : δ ^ 2 - 2 ∈ P ^ 4 := by
    have hz := Ideal.pow_le_pow_right (I := P) (show 4 ≤ 6 by decide) delta_quadratic_mem
    convert (P ^ 4).sub_mem hz hfour using 1 <;> ring
  have hdf : δ ^ 4 - 4 ∈ P ^ (4 + 6) := by
    rw [show δ ^ 4 - 4 = (δ ^ 2 - 2) * (δ ^ 2 + 2) by ring]
    simpa only [← pow_add] using Ideal.mul_mem_mul hminus delta_quadratic_mem
  have hd4 : δ ^ 4 ∈ P ^ 4 := Ideal.pow_mem_pow delta_mem_ramified 4
  have h := power_sub_power_mem (δ ^ 4) 4 4 6 hd4 hfour hdf 5
  have ht : (4 : O) ^ 5 = (2 : O) ^ 10 := by norm_num
  simpa only [← pow_mul, ht] using h

private theorem integralFactor_linear (a : ℤ) (n : ℕ) : integralFactor a n =
    ((a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k : ℤ) : O) -
      (((n : ℤ) + 1 : ℤ) : O) * theta := by
  apply RingOfIntegers.coe_injective
  change (integralFactor a n : K28Cubic.K) =
    ((a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k : ℤ) : K28Cubic.K) -
      (((n : ℤ) + 1 : ℤ) : K28Cubic.K) * (theta : K28Cubic.K)
  exact coe_integralFactor_value a n

private theorem scaled_factor_linear (a : ℤ) (n : ℕ) :
    dyadicScale * integralFactor a n = (2 : O) ^ 10 *
      ((((T * a + ((n : ℤ) + 1) * L : ℤ) : O)) -
        (((((n : ℤ) + 1) * C0 : ℤ) : O)) * δ) + (((n : ℤ) + 1 : ℤ) : O) * Q := by
  have hc : (K28Cubic.c1 : O) = (2 : O) ^ 10 * (C0 : O) := by
    exact_mod_cast (show K28Cubic.c1 = (2 : ℤ) ^ 10 * C0 by decide)
  have hk : (D : O) - (H : O) * (K28Cubic.k : O) = (2 : O) ^ 10 * (L : O) := by
    exact_mod_cast (show D - H * K28Cubic.k = (2 : ℤ) ^ 10 * L by decide)
  rw [integralFactor_linear]
  unfold dyadicScale T
  push_cast
  linear_combination ((n : O) + 1) * delta_transform + ((n : O) + 1) * hk +
    ((H : O) * (a : O) - ((n : O) + 1) * δ) * hc

private theorem scaled_factor_residue (a : ℤ) (n : ℕ) :
    dyadicScale * integralFactor a n - (2 : O) ^ 10 *
      ((a : O) + (((-5 * ((n : ℤ) + 1) : ℤ)) : O) * δ) ∈ P ^ 26 := by
  let b : ℤ := (n : ℤ) + 1
  have hT : ((T - 1 : ℤ) : O) ∈ P ^ 6 := cast_mem_of_two_pow_dvd 3 _ (by decide)
  have hL : (L : O) ∈ P ^ 6 := cast_mem_of_two_pow_dvd 3 _ (by decide)
  have hC : ((5 - C0 : ℤ) : O) ∈ P ^ 6 := cast_mem_of_two_pow_dvd 3 _ (by decide)
  have h₁ : (2 : O) ^ 10 * (((T - 1 : ℤ) : O) * (a : O) + (b : O) * (L : O) +
      ((5 - C0 : ℤ) : O) * (b : O) * δ) ∈ P ^ 26 := by
    have h := (P ^ 6).add_mem ((P ^ 6).add_mem (Ideal.mul_mem_right (a : O) _ hT)
      (Ideal.mul_mem_left _ (b : O) hL)) (Ideal.mul_mem_right δ _ (Ideal.mul_mem_right (b : O) _ hC))
    simpa only [← pow_add] using Ideal.mul_mem_mul (two_pow_mem_ramified 10) h
  have h₂ : (b : O) * Q ∈ P ^ 26 :=
    Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (I := P) (show 26 ≤ 46 by decide) Q_mem)
  convert (P ^ 26).add_mem h₁ h₂ using 1
  rw [scaled_factor_linear]
  dsimp [b]
  push_cast
  ring

/-- Uniformizer exponent and integral coordinate digit for one original row. -/
def rowExponent (x : ℤ × ℕ) : ℕ := if x.1 % 2 = 0 then 21 else 20

def rowPair (x : ℤ × ℕ) : ℤ × ℤ :=
  let v := -5 * ((x.2 : ℤ) + 1)
  if x.1 % 2 = 0 then (v, -(x.1 / 2)) else (x.1, v)

def pairElement (r : ℤ × ℤ) : O := (r.1 : O) + (r.2 : O) * δ

theorem dyadic_row (x : ℤ × ℕ) :
    dyadicScale * integralFactor x.1 x.2 - δ ^ rowExponent x * pairElement (rowPair x) ∈
      P ^ (rowExponent x + 5) := by
  rcases x with ⟨a, n⟩
  let v : ℤ := -5 * ((n : ℤ) + 1)
  have h₀ := scaled_factor_residue a n
  change dyadicScale * integralFactor a n - (2 : O) ^ 10 * ((a : O) + (v : O) * δ) ∈ P ^ 26 at h₀
  by_cases he : a % 2 = 0
  · simp only [rowExponent, rowPair, Prod.fst, Prod.snd, he, if_pos, pairElement]
    change dyadicScale * integralFactor a n - δ ^ 21 *
      ((v : O) + ((-(a / 2) : ℤ) : O) * δ) ∈ P ^ 26
    have ha : a = 2 * (a / 2) := by omega
    have ha' : (a : O) = 2 * ((a / 2 : ℤ) : O) := by exact_mod_cast ha
    have h₁ : ((2 : O) ^ 10) * (((a : O) + (v : O) * δ) -
        δ * ((v : O) + ((-(a / 2) : ℤ) : O) * δ)) ∈ P ^ 26 := by
      rw [show (a : O) + (v : O) * δ - δ * ((v : O) + ((-(a / 2) : ℤ) : O) * δ) =
        ((a / 2 : ℤ) : O) * (δ ^ 2 + 2) by push_cast; linear_combination ha']
      simpa only [← pow_add] using Ideal.mul_mem_mul (two_pow_mem_ramified 10)
        (Ideal.mul_mem_left _ _ delta_quadratic_mem : _ ∈ P ^ 6)
    have hm : (2 : O) ^ 10 - δ ^ 20 ∈ P ^ 26 := by
      simpa only [neg_sub] using (P ^ 26).neg_mem delta_twenty_sub_two_ten_mem
    have h₂ : ((2 : O) ^ 10 - δ ^ 20) * (δ * ((v : O) + ((-(a / 2) : ℤ) : O) * δ)) ∈ P ^ 26 :=
      Ideal.mul_mem_right _ _ hm
    convert (P ^ 26).add_mem ((P ^ 26).add_mem h₀ h₁) h₂ using 1
    rw [show δ ^ 21 = δ ^ 20 * δ by rw [← pow_succ]]
    ring
  · simp only [rowExponent, rowPair, Prod.fst, Prod.snd, he, if_neg, pairElement]
    change dyadicScale * integralFactor a n - δ ^ 20 * ((a : O) + (v : O) * δ) ∈ P ^ 25
    apply Ideal.pow_le_pow_right (I := ramifiedTwo.asIdeal) (show 25 ≤ 26 by decide)
    have h := Ideal.mul_mem_right ((a : O) + (v : O) * δ) _
      ((P ^ 26).neg_mem delta_twenty_sub_two_ten_mem)
    rw [neg_sub] at h
    convert (P ^ 26).add_mem h₀ h using 1
    ring

#print sig delta_quadratic_mem
#print sig dyadic_row
#print axioms delta_quadratic_mem
#print axioms dyadic_row

end
end Elkies28.RamifiedTwoRepair
