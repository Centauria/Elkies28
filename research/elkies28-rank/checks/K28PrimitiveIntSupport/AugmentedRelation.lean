import K28PrimitiveIntSupport
import K28Audit.AxiomCheck

namespace Elkies28.K28PrimitiveIntSupport.AugmentedRelation

/-- The selected relation and coefficient -det at the sentinel sum to zero.
This supplies algebra only; its hypotheses do not supply primitive data. -/
theorem augmented_zero (q : Nat → Int) (det : Int) (total rowFour : Int)
    (h : total = det * rowFour) :
    total + withRowFour q det 92638 * rowFour = 0 := by
  rw [withRowFour_rowFour, h]
  ring

#print sig augmented_zero
#print axioms augmented_zero
assert_axioms_only augmented_zero
end Elkies28.K28PrimitiveIntSupport.AugmentedRelation
