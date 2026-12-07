import K28Special
import raw.K28C288
import raw.K28C289
import raw.K28C290
import raw.K28C291
import raw.K28C292
import raw.K28C293
import raw.K28C294
import raw.K28C295

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N036
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C288.rawData ++
  Elkies28.K28C289.rawData ++
  Elkies28.K28C290.rawData ++
  Elkies28.K28C291.rawData ++
  Elkies28.K28C292.rawData ++
  Elkies28.K28C293.rawData ++
  Elkies28.K28C294.rawData ++
  Elkies28.K28C295.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C288.rawData_length,
    Elkies28.K28C289.rawData_length,
    Elkies28.K28C290.rawData_length,
    Elkies28.K28C291.rawData_length,
    Elkies28.K28C292.rawData_length,
    Elkies28.K28C293.rawData_length,
    Elkies28.K28C294.rawData_length,
    Elkies28.K28C295.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 57600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C288.rawData_rawColumns,
    Elkies28.K28C289.rawData_rawColumns,
    Elkies28.K28C290.rawData_rawColumns,
    Elkies28.K28C291.rawData_rawColumns,
    Elkies28.K28C292.rawData_rawColumns,
    Elkies28.K28C293.rawData_rawColumns,
    Elkies28.K28C294.rawData_rawColumns,
    Elkies28.K28C295.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N036
