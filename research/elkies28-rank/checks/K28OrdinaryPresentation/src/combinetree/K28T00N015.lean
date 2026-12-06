import K28Special
import raw.K28C120
import raw.K28C121
import raw.K28C122
import raw.K28C123
import raw.K28C124
import raw.K28C125
import raw.K28C126
import raw.K28C127

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N015
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C120.rawData ++
  Elkies28.K28C121.rawData ++
  Elkies28.K28C122.rawData ++
  Elkies28.K28C123.rawData ++
  Elkies28.K28C124.rawData ++
  Elkies28.K28C125.rawData ++
  Elkies28.K28C126.rawData ++
  Elkies28.K28C127.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C120.rawData_length,
    Elkies28.K28C121.rawData_length,
    Elkies28.K28C122.rawData_length,
    Elkies28.K28C123.rawData_length,
    Elkies28.K28C124.rawData_length,
    Elkies28.K28C125.rawData_length,
    Elkies28.K28C126.rawData_length,
    Elkies28.K28C127.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 24000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C120.rawData_rawColumns,
    Elkies28.K28C121.rawData_rawColumns,
    Elkies28.K28C122.rawData_rawColumns,
    Elkies28.K28C123.rawData_rawColumns,
    Elkies28.K28C124.rawData_rawColumns,
    Elkies28.K28C125.rawData_rawColumns,
    Elkies28.K28C126.rawData_rawColumns,
    Elkies28.K28C127.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N015
