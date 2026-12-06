import K28Special
import raw.K28C240
import raw.K28C241
import raw.K28C242
import raw.K28C243
import raw.K28C244
import raw.K28C245
import raw.K28C246
import raw.K28C247

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N030
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C240.rawData ++
  Elkies28.K28C241.rawData ++
  Elkies28.K28C242.rawData ++
  Elkies28.K28C243.rawData ++
  Elkies28.K28C244.rawData ++
  Elkies28.K28C245.rawData ++
  Elkies28.K28C246.rawData ++
  Elkies28.K28C247.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C240.rawData_length,
    Elkies28.K28C241.rawData_length,
    Elkies28.K28C242.rawData_length,
    Elkies28.K28C243.rawData_length,
    Elkies28.K28C244.rawData_length,
    Elkies28.K28C245.rawData_length,
    Elkies28.K28C246.rawData_length,
    Elkies28.K28C247.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 48000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C240.rawData_rawColumns,
    Elkies28.K28C241.rawData_rawColumns,
    Elkies28.K28C242.rawData_rawColumns,
    Elkies28.K28C243.rawData_rawColumns,
    Elkies28.K28C244.rawData_rawColumns,
    Elkies28.K28C245.rawData_rawColumns,
    Elkies28.K28C246.rawData_rawColumns,
    Elkies28.K28C247.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N030
