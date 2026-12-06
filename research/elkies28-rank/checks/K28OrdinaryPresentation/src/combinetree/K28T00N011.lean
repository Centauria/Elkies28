import K28Special
import raw.K28C088
import raw.K28C089
import raw.K28C090
import raw.K28C091
import raw.K28C092
import raw.K28C093
import raw.K28C094
import raw.K28C095

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N011
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C088.rawData ++
  Elkies28.K28C089.rawData ++
  Elkies28.K28C090.rawData ++
  Elkies28.K28C091.rawData ++
  Elkies28.K28C092.rawData ++
  Elkies28.K28C093.rawData ++
  Elkies28.K28C094.rawData ++
  Elkies28.K28C095.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C088.rawData_length,
    Elkies28.K28C089.rawData_length,
    Elkies28.K28C090.rawData_length,
    Elkies28.K28C091.rawData_length,
    Elkies28.K28C092.rawData_length,
    Elkies28.K28C093.rawData_length,
    Elkies28.K28C094.rawData_length,
    Elkies28.K28C095.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 17600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C088.rawData_rawColumns,
    Elkies28.K28C089.rawData_rawColumns,
    Elkies28.K28C090.rawData_rawColumns,
    Elkies28.K28C091.rawData_rawColumns,
    Elkies28.K28C092.rawData_rawColumns,
    Elkies28.K28C093.rawData_rawColumns,
    Elkies28.K28C094.rawData_rawColumns,
    Elkies28.K28C095.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N011
