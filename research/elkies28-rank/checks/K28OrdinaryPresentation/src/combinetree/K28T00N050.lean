import K28Special
import raw.K28C400
import raw.K28C401
import raw.K28C402
import raw.K28C403
import raw.K28C404
import raw.K28C405
import raw.K28C406
import raw.K28C407

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N050
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C400.rawData ++
  Elkies28.K28C401.rawData ++
  Elkies28.K28C402.rawData ++
  Elkies28.K28C403.rawData ++
  Elkies28.K28C404.rawData ++
  Elkies28.K28C405.rawData ++
  Elkies28.K28C406.rawData ++
  Elkies28.K28C407.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C400.rawData_length,
    Elkies28.K28C401.rawData_length,
    Elkies28.K28C402.rawData_length,
    Elkies28.K28C403.rawData_length,
    Elkies28.K28C404.rawData_length,
    Elkies28.K28C405.rawData_length,
    Elkies28.K28C406.rawData_length,
    Elkies28.K28C407.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 80000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C400.rawData_rawColumns,
    Elkies28.K28C401.rawData_rawColumns,
    Elkies28.K28C402.rawData_rawColumns,
    Elkies28.K28C403.rawData_rawColumns,
    Elkies28.K28C404.rawData_rawColumns,
    Elkies28.K28C405.rawData_rawColumns,
    Elkies28.K28C406.rawData_rawColumns,
    Elkies28.K28C407.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N050
