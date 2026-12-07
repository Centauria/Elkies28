import K28OrdinaryPresentation

set_option maxRecDepth 100000
set_option maxHeartbeats 200000

/-!
# Label-based lookup in the actual raw column family
-/

namespace Elkies28.K28RawPrimeLookup

noncomputable section

open Elkies28.K28OrdinaryPresentation
open Elkies28.K28Column

/-- The accepted raw-column range identifies the label at every lookup index. -/
theorem rawData_getElem_rawColumn {i : ℕ} (hi : i < rawData.length) :
    rawData[i].rawColumn = i := by
  have h := congrArg (fun l : List ℕ => l[i]?) rawData_rawColumns
  have hi' : i < 92945 := by
    rw [← rawData_length]
    exact hi
  simpa only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_range hi', Option.map_some, Option.some.injEq] using h

#print sig Elkies28.K28RawPrimeLookup.rawData_getElem_rawColumn
#print axioms Elkies28.K28RawPrimeLookup.rawData_getElem_rawColumn

end
end Elkies28.K28RawPrimeLookup
