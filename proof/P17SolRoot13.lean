import P17SolArithmetic
import K28PrimeFromLinearFactor

open scoped nonZeroDivisors
open NumberField IsDedekindDomain Polynomial
open Elkies28.IntermediatePrimes Elkies28.ValuationCompleteness.Delta17
open SeventeenCertificate.SimpleRoot8 (basisDen basisB basisC scaledFactor delta_eval_zero)
open SeventeenCertificate.Sol

namespace SeventeenCertificate.Sol.Root13

noncomputable section

abbrev w : HeightOneSpectrum O := deltaPrime13
abbrev pi : O := delta - (13 : O)
local notation "J" => w.asIdeal

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private local instance : w.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}) := by
  let T := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
    ⟨deltaQ13.map (Int.castRingHom (ZMod 17)), deltaQ13_mem⟩
  change T.1.LiesOver _
  exact T.2.2

lemma pi_mem : pi ∈ J := by
  rw [deltaPrime13_asIdeal]
  exact Ideal.subset_span (by right; rfl)

lemma seventeen_sq : (17 : O) ∈ J ^ 2 := by
  have hle := Ideal.le_pow_ramificationIdx' (p := Ideal.span {(17 : ℤ)}) (P := J)
  have he : (Ideal.span {(17 : ℤ)}).ramificationIdx' J = 2 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (by simp)]
    exact deltaPrime13_ramification
  rw [he] at hle
  apply hle
  change (17 : O) ∈ Ideal.map (algebraMap ℤ O) (Ideal.span {(17 : ℤ)})
  rw [Ideal.map_span]
  exact Ideal.subset_span (by simp)

lemma seventeen_mem : (17 : O) ∈ J := by
  simpa only [pow_one] using Ideal.pow_le_pow_right (show 1 ≤ 2 by decide) seventeen_sq

lemma integer_unit (a : ℤ) (ha : ¬(17 : ℤ) ∣ a) : lift a ∉ J := by
  intro h
  apply ha
  have hu : a ∈ Ideal.under ℤ J := (Ideal.mem_under ℤ J).2 (by simpa using h)
  rwa [← Ideal.LiesOver.over (p := Ideal.span {(17 : ℤ)}) (P := J),
    Ideal.mem_span_singleton] at hu

lemma pi_not_mem_sq : pi ∉ J ^ 2 := by
  intro hmem
  have hspan : Ideal.span {(17 : O), pi} ≤ J ^ 2 := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact seventeen_sq
    · exact hmem
  have hle : J ≤ J ^ 2 := deltaPrime13_asIdeal ▸ hspan
  exact (Ideal.pow_lt_self J w.ne_bot w.isPrime.ne_top 2 (by decide)).2 hle

lemma pi_ne_zero : pi ≠ 0 := by
  intro h
  apply pi_not_mem_sq
  rw [h]
  exact Ideal.zero_mem _

lemma pi_val : w.intValuation pi = WithZero.exp (-1) := by
  apply Elkies28.ParityCertificate.intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
    w pi_ne_zero (n := 1)
  · simpa using pi_mem
  · simpa using pi_not_mem_sq

lemma two_not_mem : (2 : O) ∉ J := integer_unit 2 (by decide)

/-- `3986 ≡ 8 (mod 17)` lifts the other, simple root modulo `17³`. -/
def otherRoot : ℤ := 3986

def qLin : ℤ := deltaB + otherRoot + 26

def qConst : ℤ := deltaA + deltaB * otherRoot + otherRoot ^ 2 +
  13 * (deltaB + otherRoot) + 169

def fAtLift : ℤ := otherRoot ^ 3 + deltaB * otherRoot ^ 2 + deltaA * otherRoot + deltaC

lemma int_mem17 (a : ℤ) (h : (17 : ℤ) ∣ a) : lift a ∈ J ^ 2 :=
  int_mem_of_dvd w 17 a 2 seventeen_sq h

lemma int_mem17pow (a : ℤ) (m : ℕ) (h : (17 : ℤ) ^ m ∣ a) : lift a ∈ J ^ (2 * m) :=
  int_pow_mem_of_dvd w 17 a 2 m seventeen_sq h

/-- In the ramified branch, `δ - otherRoot` is a unit. Divisibility of the
    cubic residual therefore puts the centered quadratic in `J^6`. -/
theorem quadratic_mem : pi ^ 2 + lift qLin * pi + lift qConst ∈ J ^ 6 := by
  have hunit : delta - lift otherRoot ∉ J := by
    intro hm
    have hu : lift (otherRoot - 13) ∈ J := by
      convert w.asIdeal.sub_mem pi_mem hm using 1
      simp only [pi, lift, Int.cast_sub, Int.cast_ofNat]
      ring
    exact integer_unit (otherRoot - 13) (by decide) hu
  have hdelta : delta ^ 3 + lift deltaB * delta ^ 2 + lift deltaA * delta + lift deltaC = 0 := by
    simpa only [deltaPoly, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq,
      eq_intCast, map_intCast] using delta_eval_zero
  have hf : (delta - lift otherRoot) * (pi ^ 2 + lift qLin * pi + lift qConst) =
      -lift fAtLift := by
    simp only [pi, lift, qLin, qConst, fAtLift, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat]
    linear_combination hdelta
  have hprod : (delta - lift otherRoot) * (pi ^ 2 + lift qLin * pi + lift qConst) ∈ J ^ 6 := by
    rw [hf]
    exact (J ^ 6).neg_mem (int_mem17pow fAtLift 3 (by decide))
  letI : w.asIdeal.IsPrime := w.isPrime
  exact (Ideal.IsPrime.mul_mem_pow J hprod).resolve_left hunit

lemma p_pow (m : ℕ) : (17 : O) ^ m ∈ J ^ (2 * m) := by
  rw [pow_mul]
  exact Ideal.pow_mem_pow seventeen_sq _

lemma pi_squared : pi ^ 2 - 9 * 17 ∈ J ^ 3 := by
  have hl : lift qLin * pi ∈ J ^ (2 + 1) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul (int_mem17 qLin (by decide)) (by simpa using pi_mem)
  have hc : lift (qConst + 9 * 17) ∈ J ^ 3 :=
    Ideal.pow_le_pow_right (show 3 ≤ 2 * 2 by decide) (int_mem17pow (qConst + 9 * 17) 2 (by decide))
  have hq : pi ^ 2 + lift qLin * pi + lift qConst ∈ J ^ 3 :=
    Ideal.pow_le_pow_right (show 3 ≤ 6 by decide) quadratic_mem
  convert (J ^ 3).sub_mem ((J ^ 3).sub_mem hq hl) hc using 1
  simp only [lift, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

lemma seventeen_squared_normalization : (17 : O) ^ 2 - 4 * pi ^ 4 ∈ J ^ 5 := by
  have hp : pi ^ 2 + 9 * 17 ∈ J ^ 2 :=
    (J ^ 2).add_mem (Ideal.pow_mem_pow pi_mem 2) ((J ^ 2).mul_mem_left 9 seventeen_sq)
  have hmul : (pi ^ 2 - 9 * 17) * (pi ^ 2 + 9 * 17) ∈ J ^ (3 + 2) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul pi_squared hp
  have hp6 : (17 : O) ^ 3 ∈ J ^ 5 := Ideal.pow_le_pow_right (show 5 ≤ 2 * 3 by decide) (p_pow 3)
  convert (J ^ 5).sub_mem ((J ^ 5).mul_mem_left (-4) hmul) ((J ^ 5).mul_mem_left 19 hp6) using 1
  ring

def rowConst (x : Row) : ℤ := 14 * x.1 + 9 * ((x.2 : ℤ) + 1)

def rowLin (x : Row) : ℤ := 8 * ((x.2 : ℤ) + 1)

def rowExp (x : Row) : ℕ := if (17 : ℤ) ∣ rowConst x then 5 else 4

def rowDigit (x : Row) : ℤ := 4 * (if (17 : ℤ) ∣ rowConst x then rowLin x else rowConst x)

def errorA : ℤ := basisDen * K28Cubic.c1 - 17 ^ 2 * 14

def errorB : ℤ := qConst - basisDen * K28Cubic.k - basisC - 13 * basisB - 169 - 17 ^ 2 * 9

def errorC : ℤ := qLin - basisB - 26 - 17 ^ 2 * 8

/-- The transported factor reduces to `17² * (14a + 9(n+1) + 8(n+1)π)`.
    Both coefficient errors are certified as multiples of `17³`, after
    *first* reducing the quadratic term at this prime. -/
theorem factor_approx (x : Row) : scaledFactor x.1 x.2 -
    (17 : O) ^ 2 * (lift (rowConst x) + lift (rowLin x) * pi) ∈ J ^ 6 := by
  let b : O := lift ((x.2 : ℤ) + 1)
  have ha := (J ^ 6).mul_mem_left (lift x.1) (int_mem17pow errorA 3 (by decide))
  have hb := (J ^ 6).mul_mem_left b (int_mem17pow errorB 3 (by decide))
  have hc := (J ^ 6).mul_mem_right pi ((J ^ 6).mul_mem_left b (int_mem17pow errorC 3 (by decide)))
  have hq := (J ^ 6).mul_mem_left b quadratic_mem
  convert (J ^ 6).sub_mem ((J ^ 6).add_mem ((J ^ 6).add_mem ha hb) hc) hq using 1
  simp only [scaledFactor, b, lift, pi, rowConst, rowLin, errorA, errorB, errorC,
    algebraMap_int_eq, eq_intCast, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_sub,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_pow, Int.cast_one]
  ring

/-- The leading exponent and residue digit follow from a single formula for
    every input pair, without trusting any per-row data from a generator. -/
theorem row_congr (x : Row) : scaledFactor x.1 x.2 - pi ^ (rowExp x) * lift (rowDigit x) ∈
    J ^ (rowExp x + 1) := by
  have h17 : (17 : O) ^ 2 ∈ J ^ 4 := p_pow 2
  by_cases h : (17 : ℤ) ∣ rowConst x
  · rw [rowExp, rowDigit, ite_eq_left h, ite_eq_left h]
    have hA : (17 : O) ^ 2 * lift (rowConst x) ∈ J ^ (4 + 2) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul h17 (int_mem17 _ h)
    have hB : ((17 : O) ^ 2 - 4 * pi ^ 4) * pi ∈ J ^ (5 + 1) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul seventeen_squared_normalization (by simpa using pi_mem)
    have hB' := (J ^ 6).mul_mem_right (lift (rowLin x)) hB
    convert (J ^ 6).add_mem (factor_approx x) ((J ^ 6).add_mem hA hB') using 1
    simp only [lift, Int.cast_mul, Int.cast_ofNat]
    ring
  · rw [rowExp, rowDigit, ite_eq_right h, ite_eq_right h]
    have h0 : scaledFactor x.1 x.2 - (17 : O) ^ 2 * (lift (rowConst x) + lift (rowLin x) * pi) ∈
        J ^ 5 := Ideal.pow_le_pow_right (show 5 ≤ 6 by decide) (factor_approx x)
    have hA := (J ^ 5).mul_mem_right (lift (rowConst x)) seventeen_squared_normalization
    have hB : (17 : O) ^ 2 * pi ∈ J ^ (4 + 1) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul h17 (by simpa using pi_mem)
    have hB' := (J ^ 5).mul_mem_right (lift (rowLin x)) hB
    convert (J ^ 5).add_mem h0 ((J ^ 5).add_mem hA hB') using 1
    simp only [lift, Int.cast_mul, Int.cast_ofNat]
    ring

#print axioms quadratic_mem
#print axioms pi_val
#print axioms row_congr

end
end SeventeenCertificate.Sol.Root13
