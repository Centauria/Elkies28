import K28Special
import raw.K28C096
import raw.K28C097
import raw.K28C098
import raw.K28C099
import raw.K28C100
import raw.K28C101
import raw.K28C102
import raw.K28C103

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N012
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C096.rawData ++
  Elkies28.K28C097.rawData ++
  Elkies28.K28C098.rawData ++
  Elkies28.K28C099.rawData ++
  Elkies28.K28C100.rawData ++
  Elkies28.K28C101.rawData ++
  Elkies28.K28C102.rawData ++
  Elkies28.K28C103.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C096.rawData_length,
    Elkies28.K28C097.rawData_length,
    Elkies28.K28C098.rawData_length,
    Elkies28.K28C099.rawData_length,
    Elkies28.K28C100.rawData_length,
    Elkies28.K28C101.rawData_length,
    Elkies28.K28C102.rawData_length,
    Elkies28.K28C103.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 19200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C096.rawData_rawColumns,
    Elkies28.K28C097.rawData_rawColumns,
    Elkies28.K28C098.rawData_rawColumns,
    Elkies28.K28C099.rawData_rawColumns,
    Elkies28.K28C100.rawData_rawColumns,
    Elkies28.K28C101.rawData_rawColumns,
    Elkies28.K28C102.rawData_rawColumns,
    Elkies28.K28C103.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N012
