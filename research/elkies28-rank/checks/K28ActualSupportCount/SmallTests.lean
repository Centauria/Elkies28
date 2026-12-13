import K28ActualSupportCount
namespace Elkies28.K28ActualSupportCount.SmallTests
open Elkies28.K28PrimitiveIntSupport


/-- This count uses the actual retained projection, not a sampled mod-p rank. -/
theorem firstSelectedRow_has_twentyOne_projected_entries :
    (rowProject (K28SelectedRowLiteralData.selectedLiteral (0 : Fin 92638))).length = 21 :=
  by decide +kernel

example :
    (rowProject (K28SelectedRowLiteralData.selectedLiteral (0 : Fin 92638))).length = 21 :=
  firstSelectedRow_has_twentyOne_projected_entries

#print axioms firstSelectedRow_has_twentyOne_projected_entries
assert_axioms_only firstSelectedRow_has_twentyOne_projected_entries

end Elkies28.K28ActualSupportCount.SmallTests
