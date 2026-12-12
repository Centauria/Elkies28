import K28AnalyticClassNumber
import K28Audit.AxiomCheck

/-!
# The regulator of a certified fundamental unit system

The relevant hypothesis is generation of the full ring-unit group by the
chosen units together with torsion.  A list of units, or an index bound by
itself, is not such a fundamental-system certificate.
-/

namespace Elkies28.K28FundamentalRegulator

open NumberField

/-- A fully saturated chosen system has regulator exactly the chosen-system
regulator, without any unit index or class-number hypothesis. -/
theorem regulator_eq_regOfFamily_of_closure_sup_torsion
    {v : Fin (NumberField.Units.rank K28Cubic.K) → (𝓞 K28Cubic.K)ˣ}
    (hv : Subgroup.closure (Set.range v) ⊔ NumberField.Units.torsion K28Cubic.K = ⊤) :
    NumberField.Units.regulator K28Cubic.K = NumberField.Units.regOfFamily v := by
  have h := NumberField.Units.regOfFamily_div_regulator v
  have hindex : (Subgroup.closure (Set.range v) ⊔
      NumberField.Units.torsion K28Cubic.K).index = 1 := by
    rw [hv, Subgroup.index_top]
  rw [hindex, Nat.cast_one, div_eq_iff
    (NumberField.Units.regulator_ne_zero K28Cubic.K), one_mul] at h
  exact h.symm

/-- More specifically, saturation against the canonical Dirichlet fundamental
system is enough: the actual full-unit generation equality follows directly
from Mathlib's Dirichlet theorem. -/
theorem regulator_eq_regOfFamily_of_fundSystem_mem_closure
    {v : Fin (NumberField.Units.rank K28Cubic.K) → (𝓞 K28Cubic.K)ˣ}
    (hv : ∀ i, NumberField.Units.fundSystem K28Cubic.K i ∈
      Subgroup.closure (Set.range v) ⊔ NumberField.Units.torsion K28Cubic.K) :
    NumberField.Units.regulator K28Cubic.K = NumberField.Units.regOfFamily v := by
  apply regulator_eq_regOfFamily_of_closure_sup_torsion
  apply top_unique
  rw [← NumberField.Units.closure_fundSystem_sup_torsion_eq_top]
  apply sup_le
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hv i
  · exact le_sup_right

#print sig Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_closure_sup_torsion
#print sig Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_fundSystem_mem_closure
#print axioms Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_closure_sup_torsion
#print axioms Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_fundSystem_mem_closure
assert_axioms_only Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_closure_sup_torsion Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_fundSystem_mem_closure

end Elkies28.K28FundamentalRegulator
