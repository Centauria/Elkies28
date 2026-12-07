import CoreExactW

open Elkies28

namespace Elkies28.CoreExact

noncomputable section

variable {C D : Type*} [AddCommGroup C] [AddCommGroup D]

/-- Finite adapter for decompositions `(pᵢ) = rᵢ²uᵢ`: their principal classes give
`2rᵢ+uᵢ = 0`, so the `uᵢ` are redundant in the exact square-class kernel. -/
theorem ker_inducedMap_eq_span_ramified {n : ℕ} (e : C →+ D)
    (he : Function.Surjective e) (r u : Fin n → C)
    (hker : e.ker = AddSubgroup.closure (Set.range r ∪ Set.range u))
    (hrel : ∀ i, (2 : ℕ) • r i + u i = 0) :
    LinearMap.ker ((inducedMap e).toZModLinearMap 2) =
      Submodule.span (ZMod 2) (Set.range fun i ↦ ClassRankMatrix.modTwoQuot C (r i)) := by
  rw [ker_inducedMap_linear e he (Set.range r ∪ Set.range u) hker]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨y, hy, rfl⟩
    rcases hy with hy | hy
    · obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    · obtain ⟨i, rfl⟩ := hy
      rw [modTwoQuot_eq_zero_of_two_nsmul_add_eq_zero (r i) (u i) (hrel i)]
      exact Submodule.zero_mem _
  · apply Submodule.span_mono
    rintro x ⟨i, rfl⟩
    exact ⟨r i, Or.inl ⟨i, rfl⟩, rfl⟩

/-- The derivative relation `z = x+y` bounds a three-generator exact kernel by dimension two. -/
theorem finrank_span_three_le_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x y z : V) (hz : z = x + y) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ![x, y, z])) ≤ 2 := by
  have hsub : Submodule.span (ZMod 2) (Set.range ![x, y, z]) ≤
      Submodule.span (ZMod 2) (Set.range ![x, y]) := by
    rw [Submodule.span_le]
    rintro w ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · rw [hz]
      exact add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
  have hpair : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ![x, y])) ≤ 2 := by
    change Set.finrank (ZMod 2) (Set.range ![x, y]) ≤ 2
    simpa using (finrank_range_le_card (R := ZMod 2) ![x, y])
  letI := Module.Finite.span_of_finite (ZMod 2) (Set.finite_range ![x, y])
  exact (Submodule.finrank_mono hsub).trans hpair

#print axioms Elkies28.CoreExact.ker_inducedMap_eq_span_ramified
#print axioms Elkies28.CoreExact.finrank_span_three_le_two

end
end Elkies28.CoreExact
