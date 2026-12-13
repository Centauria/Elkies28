import K28PrimitiveIntSupport
import K28Audit.AxiomCheck

namespace Elkies28.K28PrimitiveIntSupport.RealProbes
open Elkies28.PackedCSR
open Elkies28.K28SelectedRowLiteralData

/-- A genuine direct packed entry in selected row zero and retained column zero.
This checks actual data, but is explicitly NOT a reconstructed primitive sum. -/
private def term : Term := ⟨0, 0, 2, 1⟩
private theorem pointer_valid : termOK (fun _ => 1) 0 term = true := by decide +kernel
private theorem sum_needs_other_terms : blockOK (fun _ => 1) 0 [term] 1 = false := by decide +kernel

private theorem wrong_value : termOK (fun _ => 1) 0 ⟨0, 0, 2, 99⟩ = false := by decide +kernel
private theorem wrong_column : termOK (fun _ => 1) 1 ⟨0, 0, 2, 1⟩ = false := by decide +kernel
private theorem wrong_position : termOK (fun _ => 1) 0 ⟨0, 1, 2, 1⟩ = false := by decide +kernel
private theorem duplicate_slots : blockOK (fun _ => 1) 0 [term, term] 1 = false := by decide +kernel

/-- Empty external data cannot pretend to cause an actual zero entry to vanish. -/
private theorem actual_projection_identified : PackedCSR.lookup
    (PackedCSR.decode 131072 32 (FullData.rowCode 0)) (FullData.keepCode 0) = 1 := by decide +kernel

#print sig pointer_valid
#print sig sum_needs_other_terms
#print sig actual_projection_identified
#print axioms pointer_valid
#print axioms sum_needs_other_terms
#print axioms actual_projection_identified
assert_axioms_only pointer_valid sum_needs_other_terms actual_projection_identified
end Elkies28.K28PrimitiveIntSupport.RealProbes
