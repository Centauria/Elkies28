import K28Special
import raw.K28C376
import raw.K28C377
import raw.K28C378
import raw.K28C379
import raw.K28C380
import raw.K28C381
import raw.K28C382
import raw.K28C383

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N047
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C376.rawData ++
  Elkies28.K28C377.rawData ++
  Elkies28.K28C378.rawData ++
  Elkies28.K28C379.rawData ++
  Elkies28.K28C380.rawData ++
  Elkies28.K28C381.rawData ++
  Elkies28.K28C382.rawData ++
  Elkies28.K28C383.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C376.rawData_length,
    Elkies28.K28C377.rawData_length,
    Elkies28.K28C378.rawData_length,
    Elkies28.K28C379.rawData_length,
    Elkies28.K28C380.rawData_length,
    Elkies28.K28C381.rawData_length,
    Elkies28.K28C382.rawData_length,
    Elkies28.K28C383.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 75200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C376.rawData_rawColumns,
    Elkies28.K28C377.rawData_rawColumns,
    Elkies28.K28C378.rawData_rawColumns,
    Elkies28.K28C379.rawData_rawColumns,
    Elkies28.K28C380.rawData_rawColumns,
    Elkies28.K28C381.rawData_rawColumns,
    Elkies28.K28C382.rawData_rawColumns,
    Elkies28.K28C383.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N047
