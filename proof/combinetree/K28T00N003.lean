import K28Special
import raw.K28C024
import raw.K28C025
import raw.K28C026
import raw.K28C027
import raw.K28C028
import raw.K28C029
import raw.K28C030
import raw.K28C031

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N003
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C024.rawData ++
  Elkies28.K28C025.rawData ++
  Elkies28.K28C026.rawData ++
  Elkies28.K28C027.rawData ++
  Elkies28.K28C028.rawData ++
  Elkies28.K28C029.rawData ++
  Elkies28.K28C030.rawData ++
  Elkies28.K28C031.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C024.rawData_length,
    Elkies28.K28C025.rawData_length,
    Elkies28.K28C026.rawData_length,
    Elkies28.K28C027.rawData_length,
    Elkies28.K28C028.rawData_length,
    Elkies28.K28C029.rawData_length,
    Elkies28.K28C030.rawData_length,
    Elkies28.K28C031.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 4800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C024.rawData_rawColumns,
    Elkies28.K28C025.rawData_rawColumns,
    Elkies28.K28C026.rawData_rawColumns,
    Elkies28.K28C027.rawData_rawColumns,
    Elkies28.K28C028.rawData_rawColumns,
    Elkies28.K28C029.rawData_rawColumns,
    Elkies28.K28C030.rawData_rawColumns,
    Elkies28.K28C031.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N003
