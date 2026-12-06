import K28Special
import raw.K28C424
import raw.K28C425
import raw.K28C426
import raw.K28C427
import raw.K28C428
import raw.K28C429
import raw.K28C430
import raw.K28C431

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N053
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C424.rawData ++
  Elkies28.K28C425.rawData ++
  Elkies28.K28C426.rawData ++
  Elkies28.K28C427.rawData ++
  Elkies28.K28C428.rawData ++
  Elkies28.K28C429.rawData ++
  Elkies28.K28C430.rawData ++
  Elkies28.K28C431.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C424.rawData_length,
    Elkies28.K28C425.rawData_length,
    Elkies28.K28C426.rawData_length,
    Elkies28.K28C427.rawData_length,
    Elkies28.K28C428.rawData_length,
    Elkies28.K28C429.rawData_length,
    Elkies28.K28C430.rawData_length,
    Elkies28.K28C431.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 84800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C424.rawData_rawColumns,
    Elkies28.K28C425.rawData_rawColumns,
    Elkies28.K28C426.rawData_rawColumns,
    Elkies28.K28C427.rawData_rawColumns,
    Elkies28.K28C428.rawData_rawColumns,
    Elkies28.K28C429.rawData_rawColumns,
    Elkies28.K28C430.rawData_rawColumns,
    Elkies28.K28C431.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N053
