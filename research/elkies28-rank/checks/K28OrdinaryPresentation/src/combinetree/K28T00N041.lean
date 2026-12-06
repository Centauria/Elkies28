import K28Special
import raw.K28C328
import raw.K28C329
import raw.K28C330
import raw.K28C331
import raw.K28C332
import raw.K28C333
import raw.K28C334
import raw.K28C335

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N041
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C328.rawData ++
  Elkies28.K28C329.rawData ++
  Elkies28.K28C330.rawData ++
  Elkies28.K28C331.rawData ++
  Elkies28.K28C332.rawData ++
  Elkies28.K28C333.rawData ++
  Elkies28.K28C334.rawData ++
  Elkies28.K28C335.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C328.rawData_length,
    Elkies28.K28C329.rawData_length,
    Elkies28.K28C330.rawData_length,
    Elkies28.K28C331.rawData_length,
    Elkies28.K28C332.rawData_length,
    Elkies28.K28C333.rawData_length,
    Elkies28.K28C334.rawData_length,
    Elkies28.K28C335.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 65600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C328.rawData_rawColumns,
    Elkies28.K28C329.rawData_rawColumns,
    Elkies28.K28C330.rawData_rawColumns,
    Elkies28.K28C331.rawData_rawColumns,
    Elkies28.K28C332.rawData_rawColumns,
    Elkies28.K28C333.rawData_rawColumns,
    Elkies28.K28C334.rawData_rawColumns,
    Elkies28.K28C335.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N041
