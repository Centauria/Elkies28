import combinetree.K28T00N056
import combinetree.K28T00N057
import combinetree.K28T00N058

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T01N007
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28T00N056.rawData ++
  Elkies28.K28T00N057.rawData ++
  Elkies28.K28T00N058.rawData ++
  []

theorem rawData_length : rawData.length = 3345 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28T00N056.rawData_length,
    Elkies28.K28T00N057.rawData_length,
    Elkies28.K28T00N058.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 89600 3345 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28T00N056.rawData_rawColumns,
    Elkies28.K28T00N057.rawData_rawColumns,
    Elkies28.K28T00N058.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T01N007
