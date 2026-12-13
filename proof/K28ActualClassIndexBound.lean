import K28FundamentalRegulator
import K28Audit.AxiomCheck

/-!
# Regulator from an explicit saturated unit system

This contains only the algebraic conversion; none of the external unit
candidates are assumed to produce the missing actual ring units.
-/
namespace Elkies28.K28ActualClassIndexBound
open NumberField

/-- Equality of the standard unit-subgroup index to one identifies the ordinary
regulator with the finite family's logarithm determinant. -/
theorem regulator_eq_of_index_one (v : Fin (Units.rank K28Cubic.K) → (𝓞 K28Cubic.K)ˣ)
    (hi : (Subgroup.closure (Set.range v) ⊔ Units.torsion K28Cubic.K).index = 1) :
    Units.regulator K28Cubic.K = Units.regOfFamily v := by
  have h := Units.regOfFamily_div_regulator v
  rw [hi, Nat.cast_one, div_eq_iff (Units.regulator_ne_zero K28Cubic.K), one_mul] at h
  exact h.symm

#print sig Elkies28.K28ActualClassIndexBound.regulator_eq_of_index_one
#print sig Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_closure_sup_torsion
#print sig Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_fundSystem_mem_closure
#print sig NumberField.Units.regOfFamily_div_regulator
#print axioms Elkies28.K28ActualClassIndexBound.regulator_eq_of_index_one
#print axioms Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_closure_sup_torsion
#print axioms Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_fundSystem_mem_closure
#print axioms NumberField.Units.regOfFamily_div_regulator
assert_axioms_only Elkies28.K28ActualClassIndexBound.regulator_eq_of_index_one
  Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_closure_sup_torsion
  Elkies28.K28FundamentalRegulator.regulator_eq_regOfFamily_of_fundSystem_mem_closure
  NumberField.Units.regOfFamily_div_regulator

end Elkies28.K28ActualClassIndexBound
