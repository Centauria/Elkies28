/-
DKSW arXiv:2310.16399v1, printed p.13, Lemma 2.9: the ring-theoretic core.

This is an isolated Lean 4.33.1 replay of `span_singleton_eq_of_components` from
`.scratch/literature/erh-totally-real/lean/Lib/General/Algebra/FittingIdealComponents.lean`.
It deliberately does not assume a Ritter--Weiss module, a presentation, or a Fitting ideal.
The later Fitting-ideal statement follows after base change; that is a separate interface.
-/
import Mathlib

namespace DKSW.SourceDAG

/-- Let `f₁ : R → R₁` be surjective and `(f₁,f₂) : R → R₁ × R₂` be injective.
If `x` and `θ` both vanish in `R₂` and generate the same ideal in `R₁`, then they
generate the same ideal in `R`.  This is the exact algebraic hypothesis pattern in
DKSW Lemma 2.9, with the complementary character component denoted `R₂`. -/
theorem span_singleton_eq_of_components
    {R R₁ R₂ : Type*} [CommRing R] [CommRing R₁] [CommRing R₂]
    (f₁ : R →+* R₁) (f₂ : R →+* R₂)
    (h_surj : Function.Surjective f₁)
    (h_inj : ∀ r : R, f₁ r = 0 → f₂ r = 0 → r = 0)
    {x θ : R} (hx₂ : f₂ x = 0) (hθ₂ : f₂ θ = 0)
    (h₁ : Ideal.span {f₁ x} = Ideal.span {f₁ θ}) :
    Ideal.span {x} = Ideal.span {θ} := by
  have key : ∀ {a b : R}, f₂ a = 0 → f₂ b = 0 →
      f₁ a ∈ Ideal.span {f₁ b} → a ∈ Ideal.span {b} := by
    intro a b ha hb hab
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hab
    obtain ⟨w, rfl⟩ := h_surj v
    have h0 : a - w * b = 0 := by
      refine h_inj _ ?_ ?_
      · rw [map_sub, map_mul, hv, sub_self]
      · rw [map_sub, map_mul, ha, hb, mul_zero, sub_self]
    rw [sub_eq_zero.1 h0]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem]
    exact key hx₂ hθ₂ (h₁ ▸ Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact key hθ₂ hx₂ (h₁ ▸ Ideal.mem_span_singleton_self _)

/-- Divisibility form of the same reconstruction, retaining both inclusions explicitly.
This is useful when the source first proves only `Fitt ⊆ (Θ)` on the surviving component. -/
theorem mem_span_singleton_of_components
    {R R₁ R₂ : Type*} [CommRing R] [CommRing R₁] [CommRing R₂]
    (f₁ : R →+* R₁) (f₂ : R →+* R₂)
    (h_surj : Function.Surjective f₁)
    (h_inj : ∀ r : R, f₁ r = 0 → f₂ r = 0 → r = 0)
    {a b : R} (ha₂ : f₂ a = 0) (hb₂ : f₂ b = 0)
    (ha : f₁ a ∈ Ideal.span {f₁ b}) : a ∈ Ideal.span {b} := by
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨w, rfl⟩ := h_surj v
  have h0 : a - w * b = 0 := by
    refine h_inj _ ?_ ?_
    · rw [map_sub, map_mul, hv, sub_self]
    · rw [map_sub, map_mul, ha₂, hb₂, mul_zero, sub_self]
  rw [sub_eq_zero.1 h0]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

#print axioms DKSW.SourceDAG.span_singleton_eq_of_components
#print axioms DKSW.SourceDAG.mem_span_singleton_of_components

end DKSW.SourceDAG
