import combinetree.K28T00N032
import combinetree.K28T00N033
import combinetree.K28T00N034
import combinetree.K28T00N035
import combinetree.K28T00N036
import combinetree.K28T00N037
import combinetree.K28T00N038
import combinetree.K28T00N039

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T01N004
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28T00N032.rawData ++
  Elkies28.K28T00N033.rawData ++
  Elkies28.K28T00N034.rawData ++
  Elkies28.K28T00N035.rawData ++
  Elkies28.K28T00N036.rawData ++
  Elkies28.K28T00N037.rawData ++
  Elkies28.K28T00N038.rawData ++
  Elkies28.K28T00N039.rawData ++
  []

theorem rawData_length : rawData.length = 12800 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28T00N032.rawData_length,
    Elkies28.K28T00N033.rawData_length,
    Elkies28.K28T00N034.rawData_length,
    Elkies28.K28T00N035.rawData_length,
    Elkies28.K28T00N036.rawData_length,
    Elkies28.K28T00N037.rawData_length,
    Elkies28.K28T00N038.rawData_length,
    Elkies28.K28T00N039.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 51200 12800 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28T00N032.rawData_rawColumns,
    Elkies28.K28T00N033.rawData_rawColumns,
    Elkies28.K28T00N034.rawData_rawColumns,
    Elkies28.K28T00N035.rawData_rawColumns,
    Elkies28.K28T00N036.rawData_rawColumns,
    Elkies28.K28T00N037.rawData_rawColumns,
    Elkies28.K28T00N038.rawData_rawColumns,
    Elkies28.K28T00N039.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T01N004
