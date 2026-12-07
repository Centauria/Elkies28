/-
Actual nonscalar raw-row semantics above 41.

Zero-based RelationInput row 16 is a+b*alpha with
  a = -14788602452739, b = 1.
In the monic model alpha=-(theta+k)/c1, so c1*(a+b*alpha) is the genuine
integral element row16 below.  We prove that it belongs to the maximal-order
prime for modular theta-root 9 (raw-model root 21), and to neither of the other
two primes.  Since b=1 is nonzero, ReconstructMatrix.py independently computes
raw root 21 from -a*b^{-1}; this entry agrees with the matrix reconstruction.
The GP positional permutation matters only when assigning individual ideal
objects in a later semantic instantiation, not to this numerical row match.
-/
import K28ScalarFortyOne

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RowSixteen

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28ScalarRelations

/-- The integral scaling of a raw-model element `a+b*alpha` in the monic model. -/
def scaledRaw (a b : ℤ) : 𝓞 K28Cubic.K :=
  ((a * K28Cubic.c1 - b * K28Cubic.k : ℤ) : 𝓞 K28Cubic.K) - (b : 𝓞 K28Cubic.K) * theta

/-- `c1*a-b*k` for zero-based raw relation row 16. -/
def row16Constant : ℤ := -4383330417464652544410081249

/-- The integral scale `c1*(a+b*alpha)` of the row-16 element, with `b=1`. -/
def row16 : 𝓞 K28Cubic.K := (row16Constant : 𝓞 K28Cubic.K) - theta

/-- The definition really is the integral scale of the literal raw input
`[-14788602452739,1,...]` at zero-based row 16. -/
theorem row16_eq_scaledRaw : row16 = scaledRaw (-14788602452739) 1 := by
  simp only [row16, scaledRaw, row16Constant]
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma aeval_Q0 : aeval theta Q0 = theta := by
  simp [Q0, r0]

lemma aeval_Q9 : aeval theta Q9 = theta - (9 : 𝓞 K28Cubic.K) := by
  simp [Q9, r9, map_ofNat]

lemma aeval_Q32 : aeval theta Q32 = theta - (32 : 𝓞 K28Cubic.K) := by
  simp [Q32, r32, map_ofNat]

/-- Row 16 really is in the PARI `k=1` prime `(41,theta-9)`. -/
theorem row16_mem_prime9 : row16 ∈ prime9.1 := by
  rw [prime9_eq_span]
  apply Ideal.mem_span_pair.mpr
  refine ⟨(-106910497986942744985611738 : 𝓞 K28Cubic.K), -1, ?_⟩
  rw [aeval_Q9]
  push_cast
  simp only [row16, row16Constant]
  push_cast
  ring

lemma row16_add_theta_mem_prime0_of_mem (h : row16 ∈ prime0.1) :
    (row16Constant : 𝓞 K28Cubic.K) ∈ prime0.1 := by
  have hθ : theta ∈ prime0.1 := by
    rw [prime0_eq_span]
    apply Ideal.subset_span
    simp [aeval_Q0]
  have hs := Ideal.add_mem prime0.1 h hθ
  simpa only [row16, sub_add_cancel] using hs

lemma row16_sub_theta32_mem_prime32_of_mem (h : row16 ∈ prime32.1) :
    ((row16Constant - 32 : ℤ) : 𝓞 K28Cubic.K) ∈ prime32.1 := by
  have hθ : theta - (32 : 𝓞 K28Cubic.K) ∈ prime32.1 := by
    rw [prime32_eq_span]
    apply Ideal.subset_span
    simp [aeval_Q32]
  have hs := Ideal.add_mem prime32.1 h hθ
  convert hs using 1 <;> simp only [row16] <;> push_cast <;> ring

/-- Row 16 is not in the prime for raw root 19 (theta-root 0). -/
theorem row16_not_mem_prime0 : row16 ∉ prime0.1 := by
  intro h
  have hn := row16_add_theta_mem_prime0_of_mem h
  letI : prime0.1.LiesOver (Ideal.span {(41 : ℤ)}) := prime0.2.2
  have hu : row16Constant ∈ Ideal.under ℤ prime0.1 :=
    (Ideal.mem_under ℤ prime0.1).2 (by simpa using hn)
  rw [← Ideal.LiesOver.over (p := Ideal.span {(41 : ℤ)}) (P := prime0.1),
    Ideal.mem_span_singleton] at hu
  norm_num [row16Constant] at hu

/-- Row 16 is not in the prime for raw root 17 (theta-root 32). -/
theorem row16_not_mem_prime32 : row16 ∉ prime32.1 := by
  intro h
  have hn := row16_sub_theta32_mem_prime32_of_mem h
  letI : prime32.1.LiesOver (Ideal.span {(41 : ℤ)}) := prime32.2.2
  have hu : row16Constant - 32 ∈ Ideal.under ℤ prime32.1 :=
    (Ideal.mem_under ℤ prime32.1).2 (by simpa using hn)
  rw [← Ideal.LiesOver.over (p := Ideal.span {(41 : ℤ)}) (P := prime32.1),
    Ideal.mem_span_singleton] at hu
  norm_num [row16Constant] at hu

#print axioms Elkies28.K28RowSixteen.row16_mem_prime9
#print axioms Elkies28.K28RowSixteen.row16_not_mem_prime0
#print axioms Elkies28.K28RowSixteen.row16_not_mem_prime32

end
end Elkies28.K28RowSixteen
