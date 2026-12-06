import combinetree.K28T00N040
import combinetree.K28T00N041
import combinetree.K28T00N042
import combinetree.K28T00N043
import combinetree.K28T00N044
import combinetree.K28T00N045
import combinetree.K28T00N046
import combinetree.K28T00N047

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T01N005
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28T00N040.rawData ++
  Elkies28.K28T00N041.rawData ++
  Elkies28.K28T00N042.rawData ++
  Elkies28.K28T00N043.rawData ++
  Elkies28.K28T00N044.rawData ++
  Elkies28.K28T00N045.rawData ++
  Elkies28.K28T00N046.rawData ++
  Elkies28.K28T00N047.rawData ++
  []

theorem rawData_length : rawData.length = 12800 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28T00N040.rawData_length,
    Elkies28.K28T00N041.rawData_length,
    Elkies28.K28T00N042.rawData_length,
    Elkies28.K28T00N043.rawData_length,
    Elkies28.K28T00N044.rawData_length,
    Elkies28.K28T00N045.rawData_length,
    Elkies28.K28T00N046.rawData_length,
    Elkies28.K28T00N047.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 64000 12800 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28T00N040.rawData_rawColumns,
    Elkies28.K28T00N041.rawData_rawColumns,
    Elkies28.K28T00N042.rawData_rawColumns,
    Elkies28.K28T00N043.rawData_rawColumns,
    Elkies28.K28T00N044.rawData_rawColumns,
    Elkies28.K28T00N045.rawData_rawColumns,
    Elkies28.K28T00N046.rawData_rawColumns,
    Elkies28.K28T00N047.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T01N005
