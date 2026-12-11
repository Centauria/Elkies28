import K28ModFourConsequence
import K28Audit.AxiomCheck

/-! These are generic Nakayama consequences, not data or hypotheses about the
K28 class group. -/
namespace Elkies28.K28NakayamaAnnihilator
noncomputable section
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

#print sig exists_nonzero_annihilator
#print sig finite_of_annihilator
#print axioms exists_nonzero_annihilator
#print axioms finite_of_annihilator
assert_axioms_only exists_nonzero_annihilator finite_of_annihilator

end
end Elkies28.K28NakayamaAnnihilator
