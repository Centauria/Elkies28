import K28Special
import raw.K28C112
import raw.K28C113
import raw.K28C114
import raw.K28C115
import raw.K28C116
import raw.K28C117
import raw.K28C118
import raw.K28C119

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N014
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C112.rawData ++
  Elkies28.K28C113.rawData ++
  Elkies28.K28C114.rawData ++
  Elkies28.K28C115.rawData ++
  Elkies28.K28C116.rawData ++
  Elkies28.K28C117.rawData ++
  Elkies28.K28C118.rawData ++
  Elkies28.K28C119.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C112.rawData_length,
    Elkies28.K28C113.rawData_length,
    Elkies28.K28C114.rawData_length,
    Elkies28.K28C115.rawData_length,
    Elkies28.K28C116.rawData_length,
    Elkies28.K28C117.rawData_length,
    Elkies28.K28C118.rawData_length,
    Elkies28.K28C119.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 22400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C112.rawData_rawColumns,
    Elkies28.K28C113.rawData_rawColumns,
    Elkies28.K28C114.rawData_rawColumns,
    Elkies28.K28C115.rawData_rawColumns,
    Elkies28.K28C116.rawData_rawColumns,
    Elkies28.K28C117.rawData_rawColumns,
    Elkies28.K28C118.rawData_rawColumns,
    Elkies28.K28C119.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N014
