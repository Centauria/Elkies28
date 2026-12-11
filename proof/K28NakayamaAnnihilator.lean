import K28ModFourConsequence

namespace Elkies28.K28NakayamaAnnihilator
open K28ModFourConsequence
noncomputable section
variable (G : Type*) [AddCommGroup G]

/-- Constructive output of the Nakayama proof: a finite generating set gives
an explicit nonzero annihilator, rather than merely an oracle statement. -/
structure ExplicitAnnihilator where
  generators : Fin 92618 → G
  spans : ⊤ ≤ Submodule.span ℤ (Set.range generators)
  value : ℤ
  nonzero : value ≠ 0
  annihilate : ∀ x : G, value • x = 0

omit [AddCommGroup G] in
lemma exists_nonzero_annihilator (G : Type*) [AddCommGroup G]
    [Module.Finite ℤ G] (h : ∀ x : G, ∃ y, (2 : ℤ) • x = (4 : ℤ) • y) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x : G, d • x = 0 := by
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let f := LinearMap.lsmul ℤ G (2 : ℤ)
  let P := LinearMap.range f
  have hin : P ≤ I • P := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := h x
    change (2 : ℤ) • x ∈ I • P
    rw [hy, show (4 : ℤ) = 2 * 2 by decide, mul_smul]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _))
      (show (2 : ℤ) • y ∈ P from ⟨y, rfl⟩)
  obtain ⟨r, hr, hP⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I P (Submodule.fg_range f) hin
  have hr' : (2 : ℤ) ∣ r - 1 := Ideal.mem_span_singleton.mp hr
  have hr0 : r ≠ 0 := by omega
  exact ⟨r * 2, mul_ne_zero hr0 (by decide), fun x => mul_smul r 2 x ▸ hP _ ⟨x, rfl⟩⟩

lemma finite_of_annihilator (G : Type*) [AddCommGroup G]
    [Module.Finite ℤ G] {d : ℤ} (hd : d ≠ 0) (h : ∀ x : G, d • x = 0) : Finite G :=
  Module.finite_of_fg_torsion G (fun x => ⟨⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩, h x⟩)

lemma primary_double_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (h : ∀ x : (n → ℤ) ⧸ rowRelations A, ∃ y, (2 : ℤ) • x = (4 : ℤ) • y)
    (x : AddCommGroup.primaryComponent ((n → ℤ) ⧸ rowRelations A) 2) :
    (2 : ℤ) • (x : (n → ℤ) ⧸ rowRelations A) = 0 :=
  double_eq_zero_of_primary h x.property

end
end Elkies28.K28NakayamaAnnihilator
