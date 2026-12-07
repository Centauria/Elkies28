import K28Special
import raw.K28C200
import raw.K28C201
import raw.K28C202
import raw.K28C203
import raw.K28C204
import raw.K28C205
import raw.K28C206
import raw.K28C207

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N025
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C200.rawData ++
  Elkies28.K28C201.rawData ++
  Elkies28.K28C202.rawData ++
  Elkies28.K28C203.rawData ++
  Elkies28.K28C204.rawData ++
  Elkies28.K28C205.rawData ++
  Elkies28.K28C206.rawData ++
  Elkies28.K28C207.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C200.rawData_length,
    Elkies28.K28C201.rawData_length,
    Elkies28.K28C202.rawData_length,
    Elkies28.K28C203.rawData_length,
    Elkies28.K28C204.rawData_length,
    Elkies28.K28C205.rawData_length,
    Elkies28.K28C206.rawData_length,
    Elkies28.K28C207.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 40000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C200.rawData_rawColumns,
    Elkies28.K28C201.rawData_rawColumns,
    Elkies28.K28C202.rawData_rawColumns,
    Elkies28.K28C203.rawData_rawColumns,
    Elkies28.K28C204.rawData_rawColumns,
    Elkies28.K28C205.rawData_rawColumns,
    Elkies28.K28C206.rawData_rawColumns,
    Elkies28.K28C207.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N025
