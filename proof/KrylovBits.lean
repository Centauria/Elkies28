import KrylovCert
import Mathlib.Data.Nat.Size

/-!
# Executable bit-polynomial certificates

This module turns natural-number bitset computations into the polynomial
hypotheses of `KrylovCert`.  Concrete instantiations need only use `decide`
on natural-number operations (`Nat.size`, `Nat.testBit`, `clMul`, XOR and
remainder); no decidable equality on `Polynomial` is required.
-/

namespace KrylovCert

open scoped BigOperators Polynomial
open Polynomial

/-- Every coefficient of a bit polynomial is the corresponding binary digit. -/
@[simp] theorem coeff_bitPoly (n k : Nat) :
    (bitPoly n).coeff k = if n.testBit k then 1 else 0 := by
  induction n using Nat.binaryRec generalizing k with
  | zero => simp [bitPoly]
  | bit b n ih =>
      rw [bitPoly_bit]
      cases k with
      | zero => cases b <;> simp
      | succ k =>
          rw [Nat.testBit_bit_succ]
          cases b <;> simp [ih, coeff_one]

/-- Bits at or above `Nat.size n` vanish. -/
theorem testBit_eq_false_of_size_le {n k : Nat} (h : Nat.size n ≤ k) :
    n.testBit k = false := by
  induction n using Nat.binaryRec' generalizing k with
  | zero => simp
  | bit b n hn ih =>
      have hbit : Nat.bit b n ≠ 0 := by
        rw [Nat.bit_ne_zero_iff]
        assumption
      rw [Nat.size_bit hbit] at h
      cases k with
      | zero => omega
      | succ k =>
          rw [Nat.testBit_bit_succ]
          exact ih (by omega)

/-- The top bit of a nonzero natural number is set. -/
theorem testBit_size_sub_one (n : Nat) (hn : n ≠ 0) :
    n.testBit (Nat.size n - 1) = true := by
  induction n using Nat.binaryRec' with
  | zero => exact (hn rfl).elim
  | bit b n h ih =>
      have hbit : Nat.bit b n ≠ 0 := by
        rw [Nat.bit_ne_zero_iff]
        assumption
      rw [Nat.size_bit hbit]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      by_cases hn0 : n = 0
      · subst n
        have hb : b = true := h rfl
        subst b
        simp
      · have hs : 0 < Nat.size n := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hsize : Nat.size n = (Nat.size n - 1) + 1 := by omega
        rw [hsize, Nat.testBit_bit_succ]
        exact ih hn0

/-- Exact executable degree formula; in particular this also covers zero. -/
theorem natDegree_bitPoly (n : Nat) :
    (bitPoly n).natDegree = Nat.size n - 1 := by
  by_cases hn : n = 0
  · subst n
    simp
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hs : 0 < Nat.size n := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsk : Nat.size n ≤ k := by omega
    simp [testBit_eq_false_of_size_le hsk]
  · simp [testBit_size_sub_one n hn]

/-- The endpoint coefficient of a nonzero bit polynomial is one. -/
theorem coeff_bitPoly_size_sub_one {n : Nat} (hn : n ≠ 0) :
    (bitPoly n).coeff (Nat.size n - 1) = 1 := by
  simp [testBit_size_sub_one n hn]

theorem bitPoly_ne_zero {n : Nat} (hn : n ≠ 0) : bitPoly n ≠ 0 := by
  intro h
  have hc := congrArg (fun f : (ZMod 2)[X] => f.coeff (Nat.size n - 1)) h
  simpa [coeff_bitPoly_size_sub_one hn] using hc

/-- A nonzero bit polynomial is monic. -/
theorem monic_bitPoly {n : Nat} (hn : n ≠ 0) : (bitPoly n).Monic := by
  rw [Polynomial.Monic, leadingCoeff, natDegree_bitPoly]
  exact coeff_bitPoly_size_sub_one hn

/-- Truncating a bit polynomial is taking the low bits of its natural-number
representative. -/
theorem truncate_bitPoly (N n : Nat) :
    truncate N (bitPoly n) = bitPoly (n % 2 ^ N) := by
  ext k
  rw [coeff_truncate, coeff_bitPoly, coeff_bitPoly]
  by_cases hk : k < N
  · simp [hk, Nat.testBit_mod_two_pow]
  · have hpow : 0 < 2 ^ N := Nat.pow_pos (by decide)
    have hmod : n % 2 ^ N < 2 ^ N := Nat.mod_lt _ hpow
    have hNk : N ≤ k := Nat.le_of_not_gt hk
    have hpow' : 2 ^ N ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hNk
    have hz : (n % 2 ^ N).testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hmod hpow')
    simp [hk, hz]

/-- The low-`N`-bits test is exactly divisibility by `X^N`. -/
theorem X_pow_dvd_bitPoly_of_mod_two_pow_eq_zero {N n : Nat}
    (h : n % 2 ^ N = 0) : (X : (ZMod 2)[X]) ^ N ∣ bitPoly n := by
  rw [X_pow_dvd_iff]
  intro k hk
  have ht := Nat.testBit_mod_two_pow n N k
  rw [h] at ht
  have hz : n.testBit k = false := by
    simpa [hk] using ht.symm
  simp [hz]

/-- A finite sequence agrees with a packed bit polynomial when its entries are
precisely the bits and the representative has no bit at or above `N`. -/
theorem seqPoly_eq_bitPoly {N : Nat} (b : Nat → ZMod 2) (a : Nat)
    (ha : a < 2 ^ N)
    (h : ∀ i, i < N → b i = if a.testBit i then 1 else 0) :
    seqPoly N b = bitPoly a := by
  ext k
  rw [coeff_seqPoly, coeff_bitPoly]
  by_cases hk : k < N
  · simp [hk, h k hk]
  · have hNk : N ≤ k := Nat.le_of_not_gt hk
    have hpow : 2 ^ N ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hNk
    have hz : a.testBit k = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hpow)
    simp [hk, hz]

/-- Executable Padé check: only the low `N` bits of the carryless residual
matter. -/
theorem pade_bitPoly_of_xor_mod_eq_zero {N r a p : Nat}
    (h : (clMul r a ^^^ p) % 2 ^ N = 0) :
    (X : (ZMod 2)[X]) ^ N ∣ bitPoly r * bitPoly a - bitPoly p := by
  rw [← bitPoly_clMul, CharTwo.sub_eq_add, ← bitPoly_xor]
  exact X_pow_dvd_bitPoly_of_mod_two_pow_eq_zero h

/-- Executable Bezout check using two carryless products and one XOR. -/
theorem bezout_bitPoly_of_xor_eq_one {r p u v : Nat}
    (h : clMul r u ^^^ clMul p v = 1) :
    bitPoly r * bitPoly u + bitPoly p * bitPoly v = 1 := by
  rw [← bitPoly_clMul, ← bitPoly_clMul, ← bitPoly_xor, h]
  rw [show (1 : Nat) = Nat.bit true 0 by rfl, bitPoly_bit]
  simp

/-- Fully natural-number certificate interface for the shifted rank theorem.
`a` packs the shifted scalar sequence; `hseq` is the only polynomial premise.
All remaining certificate checks reduce to natural-number computations. -/
theorem shifted_rank_le_of_bits
    {n : Type*} [Fintype n] {d N : ℕ}
    (S : Matrix n n (ZMod 2)) (v : ℕ → n → ZMod 2) (u : n → ZMod 2)
    (hv : ∀ i, v (i + 1) = S.mulVec (v i))
    (r a p ub vb : Nat)
    (hN : N = 2 * d - 1)
    (hseq : seqPoly N (fun i => u ⬝ᵥ v (i + 1)) = bitPoly a)
    (hd : 0 < d) (hr : Nat.size r = d + 1) (hp : Nat.size p ≤ d)
    (hpade : (clMul r a ^^^ p) % 2 ^ N = 0)
    (hbezout : clMul r ub ^^^ clMul p vb = 1) : d ≤ S.rank := by
  have hr0 : r ≠ 0 := by
    intro hrzero
    subst r
    simp at hr
  have hp0 : p ≠ 0 → 0 < Nat.size p := fun hpn =>
    Nat.size_pos.mpr (Nat.pos_of_ne_zero hpn)
  have hRdeg : (bitPoly r).natDegree = d := by
    rw [natDegree_bitPoly, hr]
    omega
  have hPdeg : (bitPoly p).natDegree < d := by
    rw [natDegree_bitPoly]
    by_cases hpzero : p = 0
    · simp [hpzero, hd]
    · have := hp0 hpzero
      omega
  apply shifted_rank_le_of_pade S v u hv (bitPoly r) (bitPoly p) (bitPoly ub) (bitPoly vb)
    hN hRdeg hPdeg
  · rw [hseq]
    exact pade_bitPoly_of_xor_mod_eq_zero hpade
  · exact bezout_bitPoly_of_xor_eq_one hbezout

/-- Fully natural-number certificate interface for the unshifted theorem.
Here `a` packs `u ⬝ᵥ vᵢ`, and the conclusion concerns `v₀, …, v_{d-1}`.
No containment in the image of `S` is assumed, so this theorem deliberately
concludes linear independence rather than a bound on `S.rank`. -/
theorem unshifted_linearIndependent_of_bits
    {n : Type*} [Fintype n] {d N : ℕ}
    (S : Matrix n n (ZMod 2)) (v : ℕ → n → ZMod 2) (u : n → ZMod 2)
    (hv : ∀ i, v (i + 1) = S.mulVec (v i))
    (r a p ub vb : Nat)
    (hN : N = 2 * d - 1)
    (hseq : seqPoly N (fun i => u ⬝ᵥ v i) = bitPoly a)
    (hd : 0 < d) (hr : Nat.size r = d + 1) (hp : Nat.size p ≤ d)
    (hpade : (clMul r a ^^^ p) % 2 ^ N = 0)
    (hbezout : clMul r ub ^^^ clMul p vb = 1) :
    LinearIndependent (ZMod 2) (fun j : Fin d => v j.val) := by
  have hr0 : r ≠ 0 := by
    intro hrzero
    subst r
    simp at hr
  have hp0 : p ≠ 0 → 0 < Nat.size p := fun hpn =>
    Nat.size_pos.mpr (Nat.pos_of_ne_zero hpn)
  have hRdeg : (bitPoly r).natDegree = d := by
    rw [natDegree_bitPoly, hr]
    omega
  have hPdeg : (bitPoly p).natDegree < d := by
    rw [natDegree_bitPoly]
    by_cases hpzero : p = 0
    · simp [hpzero, hd]
    · have := hp0 hpzero
      omega
  apply unshifted_linearIndependent_of_pade S v u hv
    (bitPoly r) (bitPoly p) (bitPoly ub) (bitPoly vb) hN hRdeg hPdeg
  · rw [hseq]
    exact pade_bitPoly_of_xor_mod_eq_zero hpade
  · exact bezout_bitPoly_of_xor_eq_one hbezout

end KrylovCert
