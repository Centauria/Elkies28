import K28Special
import raw.K28C128
import raw.K28C129
import raw.K28C130
import raw.K28C131
import raw.K28C132
import raw.K28C133
import raw.K28C134
import raw.K28C135

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N016
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C128.rawData ++
  Elkies28.K28C129.rawData ++
  Elkies28.K28C130.rawData ++
  Elkies28.K28C131.rawData ++
  Elkies28.K28C132.rawData ++
  Elkies28.K28C133.rawData ++
  Elkies28.K28C134.rawData ++
  Elkies28.K28C135.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C128.rawData_length,
    Elkies28.K28C129.rawData_length,
    Elkies28.K28C130.rawData_length,
    Elkies28.K28C131.rawData_length,
    Elkies28.K28C132.rawData_length,
    Elkies28.K28C133.rawData_length,
    Elkies28.K28C134.rawData_length,
    Elkies28.K28C135.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 25600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C128.rawData_rawColumns,
    Elkies28.K28C129.rawData_rawColumns,
    Elkies28.K28C130.rawData_rawColumns,
    Elkies28.K28C131.rawData_rawColumns,
    Elkies28.K28C132.rawData_rawColumns,
    Elkies28.K28C133.rawData_rawColumns,
    Elkies28.K28C134.rawData_rawColumns,
    Elkies28.K28C135.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N016
