import K28Special
import raw.K28C104
import raw.K28C105
import raw.K28C106
import raw.K28C107
import raw.K28C108
import raw.K28C109
import raw.K28C110
import raw.K28C111

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N013
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C104.rawData ++
  Elkies28.K28C105.rawData ++
  Elkies28.K28C106.rawData ++
  Elkies28.K28C107.rawData ++
  Elkies28.K28C108.rawData ++
  Elkies28.K28C109.rawData ++
  Elkies28.K28C110.rawData ++
  Elkies28.K28C111.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C104.rawData_length,
    Elkies28.K28C105.rawData_length,
    Elkies28.K28C106.rawData_length,
    Elkies28.K28C107.rawData_length,
    Elkies28.K28C108.rawData_length,
    Elkies28.K28C109.rawData_length,
    Elkies28.K28C110.rawData_length,
    Elkies28.K28C111.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 20800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C104.rawData_rawColumns,
    Elkies28.K28C105.rawData_rawColumns,
    Elkies28.K28C106.rawData_rawColumns,
    Elkies28.K28C107.rawData_rawColumns,
    Elkies28.K28C108.rawData_rawColumns,
    Elkies28.K28C109.rawData_rawColumns,
    Elkies28.K28C110.rawData_rawColumns,
    Elkies28.K28C111.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N013
