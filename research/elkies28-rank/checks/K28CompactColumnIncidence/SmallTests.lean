import K28CompactColumnIncidence
import K28Audit.AxiomCheck

namespace Elkies28.K28CompactColumnIncidence

open K28PrimitiveIntSupport K28SelectedRowLiteralData

-- A sound decoded entry cannot repair a zero coefficient, even if the source
-- field itself is assumed nonzero. This negative control requires no real entry.
example (e : SparseIncident) (_h : sparseIncidentOK 0 e = true) :
    termOK (fun _ => 0 : Nat → ℤ) 0 (sparseIncident_asTerm (fun _ => 0) e) = false := by
  simp only [termOK, sparseIncident_asTerm, Bool.and_eq_false_iff]
  simp only [decide_eq_false_iff_not, zero_mul, ne_eq, not_true_eq_false]
  simp

-- The entry decoder agrees with the actual signed field at both signs.
example : PackedCSR.signed 2 > 0 := by decide
example : PackedCSR.signed 3 < 0 := by decide

#check compact_column_relation
assert_axioms_only sparseIncidentOK_sound sparseColumnOK_block compact_column_relation

end Elkies28.K28CompactColumnIncidence
