import K28Special
import raw.K28C032
import raw.K28C033
import raw.K28C034
import raw.K28C035
import raw.K28C036
import raw.K28C037
import raw.K28C038
import raw.K28C039

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N004
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C032.rawData ++
  Elkies28.K28C033.rawData ++
  Elkies28.K28C034.rawData ++
  Elkies28.K28C035.rawData ++
  Elkies28.K28C036.rawData ++
  Elkies28.K28C037.rawData ++
  Elkies28.K28C038.rawData ++
  Elkies28.K28C039.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C032.rawData_length,
    Elkies28.K28C033.rawData_length,
    Elkies28.K28C034.rawData_length,
    Elkies28.K28C035.rawData_length,
    Elkies28.K28C036.rawData_length,
    Elkies28.K28C037.rawData_length,
    Elkies28.K28C038.rawData_length,
    Elkies28.K28C039.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 6400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C032.rawData_rawColumns,
    Elkies28.K28C033.rawData_rawColumns,
    Elkies28.K28C034.rawData_rawColumns,
    Elkies28.K28C035.rawData_rawColumns,
    Elkies28.K28C036.rawData_rawColumns,
    Elkies28.K28C037.rawData_rawColumns,
    Elkies28.K28C038.rawData_rawColumns,
    Elkies28.K28C039.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N004
