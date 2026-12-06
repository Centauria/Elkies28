import K28Special
import raw.K28C256
import raw.K28C257
import raw.K28C258
import raw.K28C259
import raw.K28C260
import raw.K28C261
import raw.K28C262
import raw.K28C263

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N032
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C256.rawData ++
  Elkies28.K28C257.rawData ++
  Elkies28.K28C258.rawData ++
  Elkies28.K28C259.rawData ++
  Elkies28.K28C260.rawData ++
  Elkies28.K28C261.rawData ++
  Elkies28.K28C262.rawData ++
  Elkies28.K28C263.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C256.rawData_length,
    Elkies28.K28C257.rawData_length,
    Elkies28.K28C258.rawData_length,
    Elkies28.K28C259.rawData_length,
    Elkies28.K28C260.rawData_length,
    Elkies28.K28C261.rawData_length,
    Elkies28.K28C262.rawData_length,
    Elkies28.K28C263.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 51200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C256.rawData_rawColumns,
    Elkies28.K28C257.rawData_rawColumns,
    Elkies28.K28C258.rawData_rawColumns,
    Elkies28.K28C259.rawData_rawColumns,
    Elkies28.K28C260.rawData_rawColumns,
    Elkies28.K28C261.rawData_rawColumns,
    Elkies28.K28C262.rawData_rawColumns,
    Elkies28.K28C263.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N032
