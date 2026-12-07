import K28Special
import raw.K28C384
import raw.K28C385
import raw.K28C386
import raw.K28C387
import raw.K28C388
import raw.K28C389
import raw.K28C390
import raw.K28C391

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N048
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C384.rawData ++
  Elkies28.K28C385.rawData ++
  Elkies28.K28C386.rawData ++
  Elkies28.K28C387.rawData ++
  Elkies28.K28C388.rawData ++
  Elkies28.K28C389.rawData ++
  Elkies28.K28C390.rawData ++
  Elkies28.K28C391.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C384.rawData_length,
    Elkies28.K28C385.rawData_length,
    Elkies28.K28C386.rawData_length,
    Elkies28.K28C387.rawData_length,
    Elkies28.K28C388.rawData_length,
    Elkies28.K28C389.rawData_length,
    Elkies28.K28C390.rawData_length,
    Elkies28.K28C391.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 76800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C384.rawData_rawColumns,
    Elkies28.K28C385.rawData_rawColumns,
    Elkies28.K28C386.rawData_rawColumns,
    Elkies28.K28C387.rawData_rawColumns,
    Elkies28.K28C388.rawData_rawColumns,
    Elkies28.K28C389.rawData_rawColumns,
    Elkies28.K28C390.rawData_rawColumns,
    Elkies28.K28C391.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N048
