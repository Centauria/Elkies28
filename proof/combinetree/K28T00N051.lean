import K28Special
import raw.K28C408
import raw.K28C409
import raw.K28C410
import raw.K28C411
import raw.K28C412
import raw.K28C413
import raw.K28C414
import raw.K28C415

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N051
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C408.rawData ++
  Elkies28.K28C409.rawData ++
  Elkies28.K28C410.rawData ++
  Elkies28.K28C411.rawData ++
  Elkies28.K28C412.rawData ++
  Elkies28.K28C413.rawData ++
  Elkies28.K28C414.rawData ++
  Elkies28.K28C415.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C408.rawData_length,
    Elkies28.K28C409.rawData_length,
    Elkies28.K28C410.rawData_length,
    Elkies28.K28C411.rawData_length,
    Elkies28.K28C412.rawData_length,
    Elkies28.K28C413.rawData_length,
    Elkies28.K28C414.rawData_length,
    Elkies28.K28C415.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 81600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C408.rawData_rawColumns,
    Elkies28.K28C409.rawData_rawColumns,
    Elkies28.K28C410.rawData_rawColumns,
    Elkies28.K28C411.rawData_rawColumns,
    Elkies28.K28C412.rawData_rawColumns,
    Elkies28.K28C413.rawData_rawColumns,
    Elkies28.K28C414.rawData_rawColumns,
    Elkies28.K28C415.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N051
