import K28Special
import raw.K28C224
import raw.K28C225
import raw.K28C226
import raw.K28C227
import raw.K28C228
import raw.K28C229
import raw.K28C230
import raw.K28C231

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N028
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C224.rawData ++
  Elkies28.K28C225.rawData ++
  Elkies28.K28C226.rawData ++
  Elkies28.K28C227.rawData ++
  Elkies28.K28C228.rawData ++
  Elkies28.K28C229.rawData ++
  Elkies28.K28C230.rawData ++
  Elkies28.K28C231.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C224.rawData_length,
    Elkies28.K28C225.rawData_length,
    Elkies28.K28C226.rawData_length,
    Elkies28.K28C227.rawData_length,
    Elkies28.K28C228.rawData_length,
    Elkies28.K28C229.rawData_length,
    Elkies28.K28C230.rawData_length,
    Elkies28.K28C231.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 44800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C224.rawData_rawColumns,
    Elkies28.K28C225.rawData_rawColumns,
    Elkies28.K28C226.rawData_rawColumns,
    Elkies28.K28C227.rawData_rawColumns,
    Elkies28.K28C228.rawData_rawColumns,
    Elkies28.K28C229.rawData_rawColumns,
    Elkies28.K28C230.rawData_rawColumns,
    Elkies28.K28C231.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N028
