import K28Special
import raw.K28C360
import raw.K28C361
import raw.K28C362
import raw.K28C363
import raw.K28C364
import raw.K28C365
import raw.K28C366
import raw.K28C367

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N045
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C360.rawData ++
  Elkies28.K28C361.rawData ++
  Elkies28.K28C362.rawData ++
  Elkies28.K28C363.rawData ++
  Elkies28.K28C364.rawData ++
  Elkies28.K28C365.rawData ++
  Elkies28.K28C366.rawData ++
  Elkies28.K28C367.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C360.rawData_length,
    Elkies28.K28C361.rawData_length,
    Elkies28.K28C362.rawData_length,
    Elkies28.K28C363.rawData_length,
    Elkies28.K28C364.rawData_length,
    Elkies28.K28C365.rawData_length,
    Elkies28.K28C366.rawData_length,
    Elkies28.K28C367.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 72000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C360.rawData_rawColumns,
    Elkies28.K28C361.rawData_rawColumns,
    Elkies28.K28C362.rawData_rawColumns,
    Elkies28.K28C363.rawData_rawColumns,
    Elkies28.K28C364.rawData_rawColumns,
    Elkies28.K28C365.rawData_rawColumns,
    Elkies28.K28C366.rawData_rawColumns,
    Elkies28.K28C367.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N045
