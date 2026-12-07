import K28SimpleTwoCounts
import K28SimpleTwoPlace
import K28SquareAtPrecision
import K28SmallRationalEnumeration

open Polynomial NumberField IsDedekindDomain WithZero
open scoped NumberField

set_option maxRecDepth 100000

namespace Elkies28.K28SimpleTwoArithmetic
noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.K28KummerWitnessData
open Elkies28.K28SimpleTwoPlace

local notation "O" => 𝓞 K28Cubic.K

lemma normalized_row (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver
    (Ideal.span {(2 : ℤ)})) (ht : theta ∈ v.asIdeal)
    (a : ℤ) (n : ℕ) (hn : n ≤ 4) :
    integralFactor a n - (2 : O) ^ rowExp n * (rowDigit n : O) ∈
      v.asIdeal ^ (rowExp n + 3) := by
  obtain ⟨hc, hb, hcmod, hdmod⟩ := row_table n hn
  obtain ⟨z, hz⟩ := hcmod
  obtain ⟨q, hq⟩ := hdmod
  have hc' : (K28Cubic.c1 : K28Cubic.K) = 2 ^ rowExp n * (reducedCoeff n : K28Cubic.K) := by
    exact_mod_cast hc.symm
  have hb' : ((n : K28Cubic.K) + 1) = 2 ^ rowExp n * (oddPart n : K28Cubic.K) := by
    exact_mod_cast hb.symm
  have htmod : (8 : O) ∈ v.asIdeal ^ 3 := by
    convert Ideal.pow_mem_pow (two_mem v hv) 3 using 1 <;> norm_num
  have hfirst : ((a * reducedCoeff n - oddPart n * (K28Cubic.k + 2) -
      rowDigit n : ℤ) : O) ∈ v.asIdeal ^ 3 := by
    have heq : a * reducedCoeff n - oddPart n * (K28Cubic.k + 2) - rowDigit n =
        8 * (a * z + q) := by linear_combination a * hz + hq
    rw [heq, Int.cast_mul]
    have hm := Ideal.mul_mem_right (I := v.asIdeal ^ 3) (b := (a * z + q : O)) htmod
    exact_mod_cast hm
  have hd : theta - 2 ∈ v.asIdeal ^ 3 := theta_sub_two_mem_cube v hv ht
  have hpow : (2 : O) ^ rowExp n ∈ v.asIdeal ^ rowExp n := Ideal.pow_mem_pow (two_mem v hv) _
  have hid : integralFactor a n - (2 : O) ^ rowExp n * (rowDigit n : O) =
      (2 : O) ^ rowExp n *
        (((a * reducedCoeff n - oddPart n * (K28Cubic.k + 2) - rowDigit n : ℤ) : O) +
          oddPart n * (2 - theta)) := by
    apply RingOfIntegers.coe_injective
    push_cast
    change ((integralFactor a n : O) : K28Cubic.K) - _ = _
    rw [coe_integralFactor_value]
    simp only [theta_coe]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
      Int.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hc']
    simp only [Int.cast_one, map_intCast, map_natCast, map_ofNat, map_pow]
    rw [hb']
    ring
  rw [hid]
  have hrest := Ideal.add_mem (v.asIdeal ^ 3) hfirst
    (Ideal.mul_mem_left (I := v.asIdeal ^ 3) (oddPart n : O)
      (show (2 - theta) ∈ v.asIdeal ^ 3 by
        simpa only [neg_sub] using (v.asIdeal ^ 3).neg_mem hd))
  simpa only [← pow_add] using Ideal.mul_mem_mul hpow hrest

lemma digit_not_mem (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver
    (Ideal.span {(2 : ℤ)})) (n : ℕ) (hn : n ≤ 4) :
    (rowDigit n : O) ∉ v.asIdeal := by
  have hodd : (rowDigit n : ℤ) % 2 = 1 := by interval_cases n <;> decide
  simpa only [Int.cast_natCast] using
    odd_intCast_not_mem v (two_mem v hv) (rowDigit n : ℤ) hodd

lemma digit_sq_sub_one_mem (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver
    (Ideal.span {(2 : ℤ)})) (n : ℕ) (hn : n ≤ 4) :
    (rowDigit n : O) ^ 2 - 1 ∈ v.asIdeal ^ 3 := by
  have h8 : (8 : O) ∈ v.asIdeal ^ 3 := by
    convert Ideal.pow_mem_pow (two_mem v hv) 3 using 1 <;> norm_num
  obtain ⟨z, hz⟩ : (8 : ℤ) ∣ (rowDigit n : ℤ) ^ 2 - 1 := by
    interval_cases n <;> decide
  rw [show (rowDigit n : O) ^ 2 - 1 = (8 : O) * (z : O) by
    exact_mod_cast hz]
  exact Ideal.mul_mem_right _ _ h8

lemma digits_not_mem (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver
    (Ideal.span {(2 : ℤ)})) (data : List (ℤ × ℕ))
    (hvalid : ∀ p ∈ data, p.2 ≤ 4) :
    (data.map fun p => (rowDigit p.2 : O)).prod ∉ v.asIdeal := by
  induction data with
  | nil =>
      intro h
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h))
  | cons p data ih =>
      simp only [List.map_cons, List.prod_cons]
      intro hm
      rcases v.isPrime.mem_or_mem hm with h | h
      · exact digit_not_mem v hv p.2 (hvalid p (by simp)) h
      · exact ih (fun q hq => hvalid q (by simp [hq])) h

lemma digits_mod_eight_eq_one (data : List (ℤ × ℕ))
    (hres : (data.map fun p => (rowDigit p.2 : ZMod 8)).prod = 1) :
    (data.map fun p => rowDigit p.2).prod % 8 = 1 := by
  have hmod : ((data.map fun p => rowDigit p.2).prod : ZMod 8) =
      ((1 : ℕ) : ZMod 8) := by
    simpa only [Nat.cast_list_prod, List.map_map, Function.comp_def, Nat.cast_one]
      using hres
  rw [ZMod.natCast_eq_natCast_iff] at hmod
  simpa only [Nat.ModEq, Nat.mod_self] using hmod

lemma digits_sub_one_mem (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver
    (Ideal.span {(2 : ℤ)})) (data : List (ℤ × ℕ))
    (hres : (data.map fun p => (rowDigit p.2 : ZMod 8)).prod = 1) :
    (data.map fun p => (rowDigit p.2 : O)).prod - 1 ∈ v.asIdeal ^ 3 := by
  have hDcast : (data.map fun p => (rowDigit p.2 : O)).prod =
      ((data.map fun p => rowDigit p.2).prod : O) := by
    simp only [Nat.cast_list_prod, List.map_map, Function.comp_def]
  obtain ⟨q, hD⟩ : ∃ q : ℕ,
      ((data.map fun p => rowDigit p.2).prod : O) - 1 = 8 * q := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, (data.map fun p => rowDigit p.2).prod = 8 * q + 1 :=
      ⟨(data.map fun p => rowDigit p.2).prod / 8,
        by have := digits_mod_eight_eq_one data hres; omega⟩
    refine ⟨q, ?_⟩
    rw [hq]
    push_cast
    ring
  rw [hDcast, hD]
  have h8 : (8 : O) ∈ v.asIdeal ^ 3 := by
    convert Ideal.pow_mem_pow (two_mem v hv) 3 using 1 <;> norm_num
  exact Ideal.mul_mem_right (b := (q : O)) (v.asIdeal ^ 3) h8

set_option maxHeartbeats 1000000 in
lemma product_isSquare_at (v : HeightOneSpectrum O) (hv : v.asIdeal.LiesOver
    (Ideal.span {(2 : ℤ)})) (ht : theta ∈ v.asIdeal)
    (data : List (ℤ × ℕ)) (e : ℕ)
    (hvalid : ∀ p ∈ data, p.2 ≤ 4)
    (hres : (data.map fun p => (rowDigit p.2 : ZMod 8)).prod = 1)
    (hsum : (data.map fun p => rowExp p.2).sum = 2 * e) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap O K28Cubic.K (integralProduct data))) := by
  let E := (data.map fun p => rowExp p.2).sum
  let D := (data.map fun p => (rowDigit p.2 : O)).prod
  let xs := data.map fun p => (integralFactor p.1 p.2, rowExp p.2, (rowDigit p.2 : O))
  have hxs : ∀ q ∈ xs, q.1 - (2 : O) ^ q.2.1 * q.2.2 ∈
      v.asIdeal ^ (q.2.1 + 3) := by
    intro q hq
    obtain ⟨⟨a, n⟩, hn, rfl⟩ := List.mem_map.mp hq
    exact normalized_row v hv ht a n (hvalid (a, n) hn)
  have hp := K28SquareAtPrecision.product_sub_pow_mul_product_mem
    v.asIdeal (2 : O) (two_mem v hv) 3 xs hxs
  have hp' : integralProduct data - (2 : O) ^ E * D ∈ v.asIdeal ^ (E + 3) := by
    simpa only [xs, E, D, List.map_map, Function.comp_def, integralProduct] using hp
  have hdig : D - 1 ∈ v.asIdeal ^ 3 := by
    simpa only [D] using digits_sub_one_mem v hv data hres
  have h2pow : (2 : O) ^ E ∈ v.asIdeal ^ (2 * e) := by
    dsimp only [E]
    rw [hsum]
    exact Ideal.pow_mem_pow (two_mem v hv) (2 * e)
  let r : O := (2 : O) ^ e
  have heq : integralProduct data - r * r =
      (integralProduct data - (2 : O) ^ E * D) + (2 : O) ^ E * (D - 1) := by
    calc
      integralProduct data - r * r =
          integralProduct data - ((2 : O) ^ e) ^ 2 := by
        dsimp only [r]
        ring
      _ = integralProduct data - (2 : O) ^ (2 * e) := by
        rw [← pow_mul, mul_comm e 2]
      _ = (integralProduct data - (2 : O) ^ E * D) +
          (2 : O) ^ E * (D - 1) := by
        dsimp only [E]
        rw [hsum]
        ring
  have hmem : integralProduct data - r * r ∈ v.asIdeal ^ (E + 3) := by
    rw [heq]
    apply Ideal.add_mem _ hp'
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (two_mem v hv) E) hdig
  refine K28SquareAtPrecision.isSquare_of_sub_mul_mem_pow v 1 e
    (intValuation_two v hv ht) (integralProduct data) r ?_
    (by simpa only [E, hsum] using hmem)
  change v.intValuation ((2 : O) ^ e) = WithZero.exp (-(e : ℤ))
  rw [map_pow, intValuation_two v hv ht]
  rw [← WithZero.exp_nsmul]
  congr 1
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- The even dyadic place is one of the small ramified places. -/
theorem simpleTwo_mem_smallKPlaces :
    K28SimpleTwoPlace.simpleTwo ∈ K28ActualKummerCharacter.smallKPlaces := by
  by_contra hnot
  exact (K28ActualKummerCharacter.two_notMem_of_notMem_smallKPlaces
    K28SimpleTwoPlace.simpleTwo hnot)
    (K28SimpleTwoPlace.two_mem K28SimpleTwoPlace.simpleTwo
      K28SimpleTwoPlace.simpleTwo_liesOver)

/-- The generated chi110 unit is a square in the completion at the selected dyadic place. -/
theorem chi110_simpleTwo_isSquare :
    IsSquare (algebraMap K28Cubic.K
      (New.LocField K28SimpleTwoPlace.simpleTwo)
      (algebraMap O K28Cubic.K chi110_integral)) := by
  apply product_isSquare_at K28SimpleTwoPlace.simpleTwo
    K28SimpleTwoPlace.simpleTwo_liesOver
    K28SimpleTwoPlace.theta_mem_simpleTwo chi110_data ((summarize chi110_data).exponent / 2)
  · exact summarize_valid (congrArg Summary.valid chi110_summary)
  · simpa only [summarize] using congrArg Summary.residue chi110_summary
  · have hEx : (summarize chi110_data).exponent = 17586 :=
      congrArg Summary.exponent chi110_summary
    calc
      (chi110_data.map fun p => rowExp p.2).sum = (summarize chi110_data).exponent :=
        summarize_exponent chi110_data
      _ = 17586 := hEx
      _ = 2 * (17586 / 2) := by norm_num
      _ = 2 * ((summarize chi110_data).exponent / 2) := by rw [hEx]

/-- The generated chi101 unit is a square in the completion at the selected dyadic place. -/
theorem chi101_simpleTwo_isSquare :
    IsSquare (algebraMap K28Cubic.K
      (New.LocField K28SimpleTwoPlace.simpleTwo)
      (algebraMap O K28Cubic.K chi101_integral)) := by
  apply product_isSquare_at K28SimpleTwoPlace.simpleTwo
    K28SimpleTwoPlace.simpleTwo_liesOver
    K28SimpleTwoPlace.theta_mem_simpleTwo chi101_data ((summarize chi101_data).exponent / 2)
  · exact summarize_valid (congrArg Summary.valid chi101_summary)
  · simpa only [summarize] using congrArg Summary.residue chi101_summary
  · have hEx : (summarize chi101_data).exponent = 17516 :=
      congrArg Summary.exponent chi101_summary
    calc
      (chi101_data.map fun p => rowExp p.2).sum = (summarize chi101_data).exponent :=
        summarize_exponent chi101_data
      _ = 17516 := hEx
      _ = 2 * (17516 / 2) := by norm_num
      _ = 2 * ((summarize chi101_data).exponent / 2) := by rw [hEx]

#print axioms chi110_simpleTwo_isSquare
#print axioms chi101_simpleTwo_isSquare
#print axioms simpleTwo_mem_smallKPlaces
#print sig product_isSquare_at
#print axioms product_isSquare_at
#print axioms normalized_row
#print axioms digits_not_mem
#print axioms digits_sub_one_mem

end
end Elkies28.K28SimpleTwoArithmetic
