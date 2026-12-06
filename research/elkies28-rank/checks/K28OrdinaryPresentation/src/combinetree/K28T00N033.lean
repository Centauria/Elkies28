import K28Special
import raw.K28C264
import raw.K28C265
import raw.K28C266
import raw.K28C267
import raw.K28C268
import raw.K28C269
import raw.K28C270
import raw.K28C271

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N033
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C264.rawData ++
  Elkies28.K28C265.rawData ++
  Elkies28.K28C266.rawData ++
  Elkies28.K28C267.rawData ++
  Elkies28.K28C268.rawData ++
  Elkies28.K28C269.rawData ++
  Elkies28.K28C270.rawData ++
  Elkies28.K28C271.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C264.rawData_length,
    Elkies28.K28C265.rawData_length,
    Elkies28.K28C266.rawData_length,
    Elkies28.K28C267.rawData_length,
    Elkies28.K28C268.rawData_length,
    Elkies28.K28C269.rawData_length,
    Elkies28.K28C270.rawData_length,
    Elkies28.K28C271.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 52800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C264.rawData_rawColumns,
    Elkies28.K28C265.rawData_rawColumns,
    Elkies28.K28C266.rawData_rawColumns,
    Elkies28.K28C267.rawData_rawColumns,
    Elkies28.K28C268.rawData_rawColumns,
    Elkies28.K28C269.rawData_rawColumns,
    Elkies28.K28C270.rawData_rawColumns,
    Elkies28.K28C271.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N033
