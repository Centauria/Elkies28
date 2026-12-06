import K28Special
import raw.K28C136
import raw.K28C137
import raw.K28C138
import raw.K28C139
import raw.K28C140
import raw.K28C141
import raw.K28C142
import raw.K28C143

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N017
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C136.rawData ++
  Elkies28.K28C137.rawData ++
  Elkies28.K28C138.rawData ++
  Elkies28.K28C139.rawData ++
  Elkies28.K28C140.rawData ++
  Elkies28.K28C141.rawData ++
  Elkies28.K28C142.rawData ++
  Elkies28.K28C143.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C136.rawData_length,
    Elkies28.K28C137.rawData_length,
    Elkies28.K28C138.rawData_length,
    Elkies28.K28C139.rawData_length,
    Elkies28.K28C140.rawData_length,
    Elkies28.K28C141.rawData_length,
    Elkies28.K28C142.rawData_length,
    Elkies28.K28C143.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 27200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C136.rawData_rawColumns,
    Elkies28.K28C137.rawData_rawColumns,
    Elkies28.K28C138.rawData_rawColumns,
    Elkies28.K28C139.rawData_rawColumns,
    Elkies28.K28C140.rawData_rawColumns,
    Elkies28.K28C141.rawData_rawColumns,
    Elkies28.K28C142.rawData_rawColumns,
    Elkies28.K28C143.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N017
