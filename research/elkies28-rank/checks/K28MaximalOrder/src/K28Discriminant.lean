import K28Maximality

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

set_option maxRecDepth 8000

namespace Elkies28.K28MaximalOrder

noncomputable section

open Elkies28.K28IndexCertificate

/-- A copy of Mathlib's chosen integral basis, reindexed by `Fin 3` using
`maximalBasis`. -/
noncomputable def chosenIntegralBasis : Module.Basis (Fin 3) ℚ K28Cubic.K :=
  (NumberField.integralBasis K28Cubic.K).reindex
    ((NumberField.integralBasis K28Cubic.K).indexEquiv maximalBasis)

/-- The integer lattice of the chosen basis of the maximal order. -/
def chosenIntegralLattice : AddSubgroup K28Cubic.K :=
  AddSubgroup.closure (Set.range chosenIntegralBasis)

theorem range_chosenIntegralBasis :
    Set.range chosenIntegralBasis = Set.range (NumberField.integralBasis K28Cubic.K) := by
  simp [chosenIntegralBasis, Basis.coe_reindex, Set.range_comp,
    NumberField.integralBasis, Basis.localizationLocalization_apply]
  apply congrArg Set.range
  funext i
  exact (NumberField.integralBasis_apply K28Cubic.K i).symm

theorem mem_chosenIntegralLattice_of_isIntegral {x : K28Cubic.K} (hx : IsIntegral ℤ x) :
    x ∈ chosenIntegralLattice := by
  rw [chosenIntegralLattice, range_chosenIntegralBasis,
    ← Submodule.span_int_eq_addSubgroupClosure]
  exact (NumberField.mem_span_integralBasis K28Cubic.K).mpr ⟨⟨x, hx⟩, rfl⟩

theorem isIntegral_of_mem_chosenIntegralLattice {x : K28Cubic.K}
    (hx : x ∈ chosenIntegralLattice) : IsIntegral ℤ x := by
  rw [chosenIntegralLattice, range_chosenIntegralBasis,
    ← Submodule.span_int_eq_addSubgroupClosure] at hx
  obtain ⟨y, hy⟩ := (NumberField.mem_span_integralBasis K28Cubic.K).mp hx
  rw [← hy]
  exact y.2

theorem lattice_le_chosenIntegralLattice : lattice ≤ chosenIntegralLattice := by
  apply (AddSubgroup.closure_le chosenIntegralLattice).mpr
  rintro x ⟨i, rfl⟩
  apply mem_chosenIntegralLattice_of_isIntegral
  apply isIntegral_of_mem_lattice
  exact AddSubgroup.subset_closure (Set.mem_range_self i)

end
end Elkies28.K28MaximalOrder
