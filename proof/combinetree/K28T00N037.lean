import K28Special
import raw.K28C296
import raw.K28C297
import raw.K28C298
import raw.K28C299
import raw.K28C300
import raw.K28C301
import raw.K28C302
import raw.K28C303

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N037
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C296.rawData ++
  Elkies28.K28C297.rawData ++
  Elkies28.K28C298.rawData ++
  Elkies28.K28C299.rawData ++
  Elkies28.K28C300.rawData ++
  Elkies28.K28C301.rawData ++
  Elkies28.K28C302.rawData ++
  Elkies28.K28C303.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C296.rawData_length,
    Elkies28.K28C297.rawData_length,
    Elkies28.K28C298.rawData_length,
    Elkies28.K28C299.rawData_length,
    Elkies28.K28C300.rawData_length,
    Elkies28.K28C301.rawData_length,
    Elkies28.K28C302.rawData_length,
    Elkies28.K28C303.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 59200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C296.rawData_rawColumns,
    Elkies28.K28C297.rawData_rawColumns,
    Elkies28.K28C298.rawData_rawColumns,
    Elkies28.K28C299.rawData_rawColumns,
    Elkies28.K28C300.rawData_rawColumns,
    Elkies28.K28C301.rawData_rawColumns,
    Elkies28.K28C302.rawData_rawColumns,
    Elkies28.K28C303.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N037
