import K28Special
import raw.K28C000
import raw.K28C001
import raw.K28C002
import raw.K28C003
import raw.K28C004
import raw.K28C005
import raw.K28C006
import raw.K28C007

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N000
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C000.rawData ++
  Elkies28.K28C001.rawData ++
  Elkies28.K28C002.rawData ++
  Elkies28.K28C003.rawData ++
  Elkies28.K28C004.rawData ++
  Elkies28.K28C005.rawData ++
  Elkies28.K28C006.rawData ++
  Elkies28.K28C007.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C000.rawData_length,
    Elkies28.K28C001.rawData_length,
    Elkies28.K28C002.rawData_length,
    Elkies28.K28C003.rawData_length,
    Elkies28.K28C004.rawData_length,
    Elkies28.K28C005.rawData_length,
    Elkies28.K28C006.rawData_length,
    Elkies28.K28C007.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 0 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C000.rawData_rawColumns,
    Elkies28.K28C001.rawData_rawColumns,
    Elkies28.K28C002.rawData_rawColumns,
    Elkies28.K28C003.rawData_rawColumns,
    Elkies28.K28C004.rawData_rawColumns,
    Elkies28.K28C005.rawData_rawColumns,
    Elkies28.K28C006.rawData_rawColumns,
    Elkies28.K28C007.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N000
