import K28Special
import raw.K28C432
import raw.K28C433
import raw.K28C434
import raw.K28C435
import raw.K28C436
import raw.K28C437
import raw.K28C438
import raw.K28C439

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N054
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C432.rawData ++
  Elkies28.K28C433.rawData ++
  Elkies28.K28C434.rawData ++
  Elkies28.K28C435.rawData ++
  Elkies28.K28C436.rawData ++
  Elkies28.K28C437.rawData ++
  Elkies28.K28C438.rawData ++
  Elkies28.K28C439.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C432.rawData_length,
    Elkies28.K28C433.rawData_length,
    Elkies28.K28C434.rawData_length,
    Elkies28.K28C435.rawData_length,
    Elkies28.K28C436.rawData_length,
    Elkies28.K28C437.rawData_length,
    Elkies28.K28C438.rawData_length,
    Elkies28.K28C439.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 86400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C432.rawData_rawColumns,
    Elkies28.K28C433.rawData_rawColumns,
    Elkies28.K28C434.rawData_rawColumns,
    Elkies28.K28C435.rawData_rawColumns,
    Elkies28.K28C436.rawData_rawColumns,
    Elkies28.K28C437.rawData_rawColumns,
    Elkies28.K28C438.rawData_rawColumns,
    Elkies28.K28C439.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N054
