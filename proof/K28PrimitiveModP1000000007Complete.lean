import K28PrimitiveModP1000000007CompleteBlocks
import K28Audit.AxiomCheck

/-!
# Complete support for the small actual modular column

The support equality is computed over all 92638 selected slots.  No external
support-completeness assertion is assumed.
-/
namespace Elkies28.K28PrimitiveModP1000000007

open scoped BigOperators
open Elkies28.K28PrimitiveModular
open Elkies28.K28PrimitiveIntSupport

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Kernel computation of the complete nonzero modular support of column 7762. -/
theorem pilot_complete_support :
    (((pilotTerms.map (sparseEntry (p := modulus))).map Prod.fst).toFinset =
      modularColumnSupport coefficient pilotColumn) :=
  complete_support_of_zero_outside pilot_checked
    (zeroOutsideOK_sound pilot_zero_outside_checked)

/-- The full 92638-term modular column, not merely the two listed terms.
The right-hand side is the checked excluded-row term and need not vanish. -/
theorem pilot_complete_modular_relation :
    (∑ slot : Fin 92638, coefficient slot.val *
      (actualA slot.val pilotColumn : ZMod modulus)) =
        denominator * (actualA 92638 pilotColumn : ZMod modulus) :=
  full_modular_column_relation pilot_checked pilot_complete_support

#print sig pilot_complete_support
#print sig pilot_complete_modular_relation
#print axioms pilot_complete_support
#print axioms pilot_complete_modular_relation
assert_axioms_only pilot_complete_support pilot_complete_modular_relation

end Elkies28.K28PrimitiveModP1000000007
