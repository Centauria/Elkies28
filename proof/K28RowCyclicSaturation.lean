import K28SelectedRowLattice
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Bounded exact coefficient component for primitive-row saturation.
This file does not assert a K28 index or an external computation. -/
namespace Elkies28.K28RowCyclicSaturation
open scoped Matrix BigOperators
open Module
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/- For integral membership use the checked Mathlib theorem
`Submodule.mem_span_range_iff_exists_fun` plus `Matrix.vecMul_eq_sum`;
the present component assumes only the resulting chosen coefficient `x`. -/

/-- If `c B = d a`, the *combined* numerator/denominator primitivity proves
`d | k` whenever `k a` lies in the selected row lattice. This is the key
minimal-denominator bridge. It requires no annihilator for the remaining
raw rows, and is exactly what the row-tape verifier's `w[row]=-d` provides. -/
theorem denominator_divides_of_smul_mem_span
    (B : Matrix n n ℤ) (a : n → ℤ) {d k : ℤ} (c : n → ℤ)
    (hB : B.det ≠ 0) (hrel : c ᵥ* B = d • a)
    (hprimitive : ∃ u : ℤ, ∃ v : n → ℤ,
      u * d + ∑ j, (v j * c j) = 1)
    (hcomb : ∃ x : n → ℤ, x ᵥ* B = k • a) : d ∣ k := by
  obtain ⟨x, hx⟩ := hcomb
  obtain ⟨u, v, hbez⟩ := hprimitive
  have hmul : (k • c) ᵥ* B = (d • x) ᵥ* B := by
    rw [Matrix.smul_vecMul, Matrix.smul_vecMul, hrel, ← mul_smul,
      mul_comm k d, hx, mul_smul]
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hB
    (show (k • c - d • x) ᵥ* B = 0 by rw [Matrix.sub_vecMul, hmul, sub_self])
  have hcoeff : k • c = d • x := sub_eq_zero.mp hz
  have hd_coord : ∀ i, d ∣ k * c i := by
    intro i
    refine ⟨x i, congrFun hcoeff i⟩
  have hdd : d ∣ k * (u * d + ∑ j, v j * c j) := by
    calc
      d ∣ k * (u * d) + k * ∑ j, v j * c j := by
        apply dvd_add ⟨k * u, by ring⟩
        rw [Finset.mul_sum]
        apply Finset.dvd_sum
        intro j _
        have hj := (hd_coord j).mul_left (v j)
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hj
      _ = _ := by ring
  rwa [hbez, mul_one] at hdd

#check denominator_divides_of_smul_mem_span

end
end Elkies28.K28RowCyclicSaturation
