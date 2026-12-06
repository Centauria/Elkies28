import K28Special
import raw.K28C232
import raw.K28C233
import raw.K28C234
import raw.K28C235
import raw.K28C236
import raw.K28C237
import raw.K28C238
import raw.K28C239

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N029
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C232.rawData ++
  Elkies28.K28C233.rawData ++
  Elkies28.K28C234.rawData ++
  Elkies28.K28C235.rawData ++
  Elkies28.K28C236.rawData ++
  Elkies28.K28C237.rawData ++
  Elkies28.K28C238.rawData ++
  Elkies28.K28C239.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C232.rawData_length,
    Elkies28.K28C233.rawData_length,
    Elkies28.K28C234.rawData_length,
    Elkies28.K28C235.rawData_length,
    Elkies28.K28C236.rawData_length,
    Elkies28.K28C237.rawData_length,
    Elkies28.K28C238.rawData_length,
    Elkies28.K28C239.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 46400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C232.rawData_rawColumns,
    Elkies28.K28C233.rawData_rawColumns,
    Elkies28.K28C234.rawData_rawColumns,
    Elkies28.K28C235.rawData_rawColumns,
    Elkies28.K28C236.rawData_rawColumns,
    Elkies28.K28C237.rawData_rawColumns,
    Elkies28.K28C238.rawData_rawColumns,
    Elkies28.K28C239.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N029
