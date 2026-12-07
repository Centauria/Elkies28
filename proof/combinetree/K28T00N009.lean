import K28Special
import raw.K28C072
import raw.K28C073
import raw.K28C074
import raw.K28C075
import raw.K28C076
import raw.K28C077
import raw.K28C078
import raw.K28C079

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N009
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C072.rawData ++
  Elkies28.K28C073.rawData ++
  Elkies28.K28C074.rawData ++
  Elkies28.K28C075.rawData ++
  Elkies28.K28C076.rawData ++
  Elkies28.K28C077.rawData ++
  Elkies28.K28C078.rawData ++
  Elkies28.K28C079.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C072.rawData_length,
    Elkies28.K28C073.rawData_length,
    Elkies28.K28C074.rawData_length,
    Elkies28.K28C075.rawData_length,
    Elkies28.K28C076.rawData_length,
    Elkies28.K28C077.rawData_length,
    Elkies28.K28C078.rawData_length,
    Elkies28.K28C079.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 14400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C072.rawData_rawColumns,
    Elkies28.K28C073.rawData_rawColumns,
    Elkies28.K28C074.rawData_rawColumns,
    Elkies28.K28C075.rawData_rawColumns,
    Elkies28.K28C076.rawData_rawColumns,
    Elkies28.K28C077.rawData_rawColumns,
    Elkies28.K28C078.rawData_rawColumns,
    Elkies28.K28C079.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N009
