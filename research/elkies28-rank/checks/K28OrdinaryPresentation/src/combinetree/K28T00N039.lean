import K28Special
import raw.K28C312
import raw.K28C313
import raw.K28C314
import raw.K28C315
import raw.K28C316
import raw.K28C317
import raw.K28C318
import raw.K28C319

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N039
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C312.rawData ++
  Elkies28.K28C313.rawData ++
  Elkies28.K28C314.rawData ++
  Elkies28.K28C315.rawData ++
  Elkies28.K28C316.rawData ++
  Elkies28.K28C317.rawData ++
  Elkies28.K28C318.rawData ++
  Elkies28.K28C319.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C312.rawData_length,
    Elkies28.K28C313.rawData_length,
    Elkies28.K28C314.rawData_length,
    Elkies28.K28C315.rawData_length,
    Elkies28.K28C316.rawData_length,
    Elkies28.K28C317.rawData_length,
    Elkies28.K28C318.rawData_length,
    Elkies28.K28C319.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 62400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C312.rawData_rawColumns,
    Elkies28.K28C313.rawData_rawColumns,
    Elkies28.K28C314.rawData_rawColumns,
    Elkies28.K28C315.rawData_rawColumns,
    Elkies28.K28C316.rawData_rawColumns,
    Elkies28.K28C317.rawData_rawColumns,
    Elkies28.K28C318.rawData_rawColumns,
    Elkies28.K28C319.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N039
