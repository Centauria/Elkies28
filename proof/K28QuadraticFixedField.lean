import K28QuadraticDegree
import Mathlib.FieldTheory.KummerExtension
import K28Audit.AxiomCheck

open scoped NumberField Classical
open New NumberField IsDedekindDomain QuotientGroup IntermediateField Module

noncomputable section

namespace Elkies28.QuadraticRepresentation

open K28Backward

/-- A nontrivial quadratic ideal-class character gives a radical generating its
existing quadratic fixed field.  This is independent of retained-prime generation. -/
theorem exists_kummer_radical_of_nontrivial
    {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) :
    ∃ (α : classQuadraticH κ) (a : K),
      (algebraMap K (classQuadraticH κ)) a = α ^ (finrank K (classQuadraticH κ)) ∧
      K⟮α⟯ = ⊤ := by
  letI := classQuadraticU_isMulCommutative κ
  letI : IsGalois K (classQuadraticH κ) := inferInstance
  letI : FiniteDimensional K (classQuadraticH κ) := inferInstance
  have hrank : Module.finrank K (classQuadraticH κ) = 2 :=
    finrank_classQuadraticH hκ2 hκ
  letI : IsCyclic Gal(classQuadraticH κ/K) :=
    isCyclic_of_prime_card
      ((IsGalois.card_aut_eq_finrank K (classQuadraticH κ)).trans hrank)
  have hpr : (primitiveRoots (Module.finrank K (classQuadraticH κ)) K).Nonempty := by
    rw [hrank]
    exact ⟨-1, (mem_primitiveRoots (k := 2) (by norm_num)).2
      (IsPrimitiveRoot.neg_one 0 (by norm_num))⟩
  obtain ⟨α, ⟨a, ha⟩, hα⟩ :=
    exists_root_adjoin_eq_top_of_isCyclic K (classQuadraticH κ) hpr
  exact ⟨α, a, ha, hα⟩

#print sig Elkies28.QuadraticRepresentation.exists_kummer_radical_of_nontrivial
assert_axioms_only Elkies28.QuadraticRepresentation.exists_kummer_radical_of_nontrivial

end Elkies28.QuadraticRepresentation
