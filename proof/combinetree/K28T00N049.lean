import K28Special
import raw.K28C392
import raw.K28C393
import raw.K28C394
import raw.K28C395
import raw.K28C396
import raw.K28C397
import raw.K28C398
import raw.K28C399

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N049
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C392.rawData ++
  Elkies28.K28C393.rawData ++
  Elkies28.K28C394.rawData ++
  Elkies28.K28C395.rawData ++
  Elkies28.K28C396.rawData ++
  Elkies28.K28C397.rawData ++
  Elkies28.K28C398.rawData ++
  Elkies28.K28C399.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C392.rawData_length,
    Elkies28.K28C393.rawData_length,
    Elkies28.K28C394.rawData_length,
    Elkies28.K28C395.rawData_length,
    Elkies28.K28C396.rawData_length,
    Elkies28.K28C397.rawData_length,
    Elkies28.K28C398.rawData_length,
    Elkies28.K28C399.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 78400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C392.rawData_rawColumns,
    Elkies28.K28C393.rawData_rawColumns,
    Elkies28.K28C394.rawData_rawColumns,
    Elkies28.K28C395.rawData_rawColumns,
    Elkies28.K28C396.rawData_rawColumns,
    Elkies28.K28C397.rawData_rawColumns,
    Elkies28.K28C398.rawData_rawColumns,
    Elkies28.K28C399.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N049
