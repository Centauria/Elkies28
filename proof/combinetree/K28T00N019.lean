import K28Special
import raw.K28C152
import raw.K28C153
import raw.K28C154
import raw.K28C155
import raw.K28C156
import raw.K28C157
import raw.K28C158
import raw.K28C159

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N019
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C152.rawData ++
  Elkies28.K28C153.rawData ++
  Elkies28.K28C154.rawData ++
  Elkies28.K28C155.rawData ++
  Elkies28.K28C156.rawData ++
  Elkies28.K28C157.rawData ++
  Elkies28.K28C158.rawData ++
  Elkies28.K28C159.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C152.rawData_length,
    Elkies28.K28C153.rawData_length,
    Elkies28.K28C154.rawData_length,
    Elkies28.K28C155.rawData_length,
    Elkies28.K28C156.rawData_length,
    Elkies28.K28C157.rawData_length,
    Elkies28.K28C158.rawData_length,
    Elkies28.K28C159.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 30400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C152.rawData_rawColumns,
    Elkies28.K28C153.rawData_rawColumns,
    Elkies28.K28C154.rawData_rawColumns,
    Elkies28.K28C155.rawData_rawColumns,
    Elkies28.K28C156.rawData_rawColumns,
    Elkies28.K28C157.rawData_rawColumns,
    Elkies28.K28C158.rawData_rawColumns,
    Elkies28.K28C159.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N019
