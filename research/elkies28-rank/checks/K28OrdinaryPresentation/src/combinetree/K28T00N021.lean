import K28Special
import raw.K28C168
import raw.K28C169
import raw.K28C170
import raw.K28C171
import raw.K28C172
import raw.K28C173
import raw.K28C174
import raw.K28C175

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N021
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C168.rawData ++
  Elkies28.K28C169.rawData ++
  Elkies28.K28C170.rawData ++
  Elkies28.K28C171.rawData ++
  Elkies28.K28C172.rawData ++
  Elkies28.K28C173.rawData ++
  Elkies28.K28C174.rawData ++
  Elkies28.K28C175.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C168.rawData_length,
    Elkies28.K28C169.rawData_length,
    Elkies28.K28C170.rawData_length,
    Elkies28.K28C171.rawData_length,
    Elkies28.K28C172.rawData_length,
    Elkies28.K28C173.rawData_length,
    Elkies28.K28C174.rawData_length,
    Elkies28.K28C175.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 33600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C168.rawData_rawColumns,
    Elkies28.K28C169.rawData_rawColumns,
    Elkies28.K28C170.rawData_rawColumns,
    Elkies28.K28C171.rawData_rawColumns,
    Elkies28.K28C172.rawData_rawColumns,
    Elkies28.K28C173.rawData_rawColumns,
    Elkies28.K28C174.rawData_rawColumns,
    Elkies28.K28C175.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N021
