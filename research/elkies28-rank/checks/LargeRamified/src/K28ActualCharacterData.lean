import K28KummerWitnessData
import K28KummerTotalPositivity

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.K28ActualCharacterData

noncomputable section

open Elkies28.K28KummerWitnessData

/-- The recovered chi110 integral Kummer element as a nonzero field unit. -/
noncomputable def chi110Unit : K28Cubic.Kˣ :=
  Units.mk0 (chi110_integral : K28Cubic.K) (by
    exact_mod_cast chi110_integral_ne_zero)

/-- The recovered chi101 integral Kummer element as a nonzero field unit. -/
noncomputable def chi101Unit : K28Cubic.Kˣ :=
  Units.mk0 (chi101_integral : K28Cubic.K) (by
    exact_mod_cast chi101_integral_ne_zero)

@[simp] theorem chi110Unit_value :
    chi110Unit.val = (chi110_integral : K28Cubic.K) := rfl

@[simp] theorem chi101Unit_value :
    chi101Unit.val = (chi101_integral : K28Cubic.K) := rfl

/-- The explicit recovered units are totally positive by chunked exact certificates. -/
theorem chi110Unit_totallyPositive : New.IsTotallyPositive chi110Unit.val := by
  rw [chi110Unit_value]
  exact Elkies28.K28PositivityPrototype.chi110_integral_isTotallyPositive

theorem chi101Unit_totallyPositive : New.IsTotallyPositive chi101Unit.val := by
  rw [chi101Unit_value]
  exact Elkies28.K28PositivityPrototype.chi101_integral_isTotallyPositive

#print sig chi110Unit
#print sig chi101Unit
#print sig chi110Unit_value
#print sig chi101Unit_value
#print axioms chi110Unit
#print axioms chi101Unit
#print axioms chi110Unit_value
#print axioms chi101Unit_value
#print sig chi110Unit_totallyPositive
#print sig chi101Unit_totallyPositive
#print axioms chi110Unit_totallyPositive
#print axioms chi101Unit_totallyPositive

end
end Elkies28.K28ActualCharacterData
