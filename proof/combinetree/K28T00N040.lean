import K28Special
import raw.K28C320
import raw.K28C321
import raw.K28C322
import raw.K28C323
import raw.K28C324
import raw.K28C325
import raw.K28C326
import raw.K28C327

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N040
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C320.rawData ++
  Elkies28.K28C321.rawData ++
  Elkies28.K28C322.rawData ++
  Elkies28.K28C323.rawData ++
  Elkies28.K28C324.rawData ++
  Elkies28.K28C325.rawData ++
  Elkies28.K28C326.rawData ++
  Elkies28.K28C327.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C320.rawData_length,
    Elkies28.K28C321.rawData_length,
    Elkies28.K28C322.rawData_length,
    Elkies28.K28C323.rawData_length,
    Elkies28.K28C324.rawData_length,
    Elkies28.K28C325.rawData_length,
    Elkies28.K28C326.rawData_length,
    Elkies28.K28C327.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 64000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C320.rawData_rawColumns,
    Elkies28.K28C321.rawData_rawColumns,
    Elkies28.K28C322.rawData_rawColumns,
    Elkies28.K28C323.rawData_rawColumns,
    Elkies28.K28C324.rawData_rawColumns,
    Elkies28.K28C325.rawData_rawColumns,
    Elkies28.K28C326.rawData_rawColumns,
    Elkies28.K28C327.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N040
