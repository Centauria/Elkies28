import K28Dyadic

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

set_option maxRecDepth 8000

namespace Elkies28.K28MaximalOrder

noncomputable section

open Elkies28.K28IndexCertificate

/-- The full-rank integral lattice spanned by the explicit basis. -/
def lattice : AddSubgroup K28Cubic.K := AddSubgroup.closure (Set.range maximalBasis)

theorem isIntegral_of_mem_lattice {x : K28Cubic.K} (hx : x ∈ lattice) : IsIntegral ℤ x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · change IsIntegral ℤ (maximalBasis 0)
        rw [maximalBasis_zero]
        exact isIntegral_one
      · change IsIntegral ℤ (maximalBasis 1)
        rw [maximalBasis_one]
        exact isIntegral_root_int
      · change IsIntegral ℤ (maximalBasis 2)
        rw [maximalBasis_two]
        exact isIntegral_eta
  | zero => exact isIntegral_zero
  | add x y _ _ hx hy => exact hx.add hy
  | neg x _ hx => exact hx.neg

theorem repr_halfVec (a b c : ℚ) (i : Fin 3) :
    maximalBasis.repr (halfVec a b c) i = (2 : ℚ)⁻¹ * (![a, b, c] i) := by
  have hform : halfVec a b c = (2 : ℚ)⁻¹ •
      (a • maximalBasis 0 + b • maximalBasis 1 + c • maximalBasis 2) := by
    rw [maximalBasis_zero, maximalBasis_one, maximalBasis_two]
    rfl
  rw [hform]
  fin_cases i <;> simp

/-- The candidate lattice is saturated at two inside the full integral closure. -/
theorem dyadic_saturated {x : K28Cubic.K} (hxint : IsIntegral ℤ x)
    (hx2 : 2 * x ∈ lattice) : x ∈ lattice := by
  let bZ := maximalBasis.addSubgroupOfClosure lattice rfl
  let n : Fin 3 → ℤ := fun i => bZ.repr ⟨2 * x, hx2⟩ i
  have hcoord (i : Fin 3) : (n i : ℚ) = 2 * maximalBasis.repr x i := by
    have h := maximalBasis.addSubgroupOfClosure_repr_apply (A := lattice)
      (h := rfl) ⟨2 * x, hx2⟩ i
    change (n i : ℚ) = _
    rw [show (n i : ℚ) = maximalBasis.repr (2 * x) i from h]
    simp only [two_mul, map_add, Finsupp.add_apply]
  let m : Fin 3 → ℤ := fun i => n i / 2
  let r : Fin 3 → ℤ := fun i => n i % 2
  have hnr (i : Fin 3) : n i = 2 * m i + r i := by
    dsimp [m, r]
    omega
  have hr (i : Fin 3) : r i = 0 ∨ r i = 1 := by
    dsimp [r]
    omega
  let t : K28Cubic.K := ∑ i, (m i) • maximalBasis i
  have htmem : t ∈ lattice := by
    apply AddSubgroup.sum_mem
    intro i hi
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  have htint : IsIntegral ℤ t := isIntegral_of_mem_lattice htmem
  have htcoord (i : Fin 3) : maximalBasis.repr t i = (m i : ℚ) := by
    classical
    simp only [t, map_sum, map_zsmul, Basis.repr_self, Finset.sum_apply',
      Finsupp.single_apply, smul_eq_mul]
    classical
    simp [Finsupp.single_apply]
  let z : K28Cubic.K := x - t
  have hzint : IsIntegral ℤ z := hxint.sub htint
  have hz : z = halfVec (r 0 : ℚ) (r 1 : ℚ) (r 2 : ℚ) := by
    apply maximalBasis.repr.injective
    ext i
    rw [map_sub, Finsupp.sub_apply, htcoord, repr_halfVec]
    have hnrQ : (n i : ℚ) = 2 * (m i : ℚ) + (r i : ℚ) := by
      exact_mod_cast hnr i
    have hc := hcoord i
    have hri : (![(r 0 : ℚ), (r 1 : ℚ), (r 2 : ℚ)] i) = (r i : ℚ) := by
      fin_cases i <;> rfl
    rw [hri]
    push_cast at hnrQ ⊢
    linarith
  have hzint' : IsIntegral ℤ (halfVec (r 0 : ℚ) (r 1 : ℚ) (r 2 : ℚ)) := hz ▸ hzint
  rcases hr 0 with h0 | h0 <;> rcases hr 1 with h1 | h1 <;> rcases hr 2 with h2 | h2
  all_goals
    first
    | (exfalso
       apply not_integral_half_eta
       simpa [h0, h1, h2] using hzint')
    | (exfalso
       apply not_integral_half_alpha
       simpa [h0, h1, h2] using hzint')
    | (exfalso
       apply not_integral_half_alpha_eta
       simpa [h0, h1, h2] using hzint')
    | (exfalso
       apply not_integral_half_one
       simpa [h0, h1, h2] using hzint')
    | (exfalso
       apply not_integral_half_one_eta
       simpa [h0, h1, h2] using hzint')
    | (exfalso
       apply not_integral_half_one_alpha
       simpa [h0, h1, h2] using hzint')
    | (exfalso
       apply not_integral_half_one_alpha_eta
       simpa [h0, h1, h2] using hzint')
    | (have hz0 : z = 0 := by
         rw [hz]
         simp [halfVec, h0, h1, h2]
       have hxt : x = t := sub_eq_zero.mp hz0
       rw [hxt]
       exact htmem)

end
end Elkies28.K28MaximalOrder

#print axioms Elkies28.K28MaximalOrder.dyadic_saturated
