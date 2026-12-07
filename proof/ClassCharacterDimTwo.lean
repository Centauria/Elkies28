import Mathlib

/-- The linear-algebra input furnished by the two explicit Kummer characters.
The evaluations are written additively in `ZMod 2`.  No number-field assertion
is hidden in this theorem. -/
theorem independent_pair_of_character_evaluations
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x y : V) (chi psi : V →ₗ[ZMod 2] ZMod 2)
    (hcx : chi x = 1) (hcy : chi y = 1)
    (hpx : psi x = 1) (hpy : psi y = 0) :
    LinearIndependent (ZMod 2) ![x, y] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hc := congrArg chi hg
  have hp := congrArg psi hg
  simp [Fin.sum_univ_succ, hcx, hcy, hpx, hpy] at hc hp
  fin_cases i
  · simpa using hp
  · simpa [hp] using hc

/-- In an `F2`-module, evaluation rows `(1,1,0)` and `(1,0,1)`, together
with `z = x+y`, force the span of the three big classes to have dimension two. -/
theorem finrank_span_three_eq_two_of_character_evaluations
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x y z : V) (chi psi : V →ₗ[ZMod 2] ZMod 2)
    (hz : z = x + y)
    (hcx : chi x = 1) (hcy : chi y = 1) (hcz : chi z = 0)
    (hpx : psi x = 1) (hpy : psi y = 0) (hpz : psi z = 1) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ![x, y, z])) = 2 := by
  have hli := independent_pair_of_character_evaluations x y chi psi hcx hcy hpx hpy
  have hspan : Submodule.span (ZMod 2) (Set.range ![x, y, z]) =
      Submodule.span (ZMod 2) (Set.range ![x, y]) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro w ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · rw [hz]
        exact add_mem (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩)
    · apply Submodule.span_mono
      rintro w ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

#print axioms independent_pair_of_character_evaluations
#print axioms finrank_span_three_eq_two_of_character_evaluations
