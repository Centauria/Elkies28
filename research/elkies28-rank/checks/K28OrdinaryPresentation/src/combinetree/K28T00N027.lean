import K28Special
import raw.K28C216
import raw.K28C217
import raw.K28C218
import raw.K28C219
import raw.K28C220
import raw.K28C221
import raw.K28C222
import raw.K28C223

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N027
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C216.rawData ++
  Elkies28.K28C217.rawData ++
  Elkies28.K28C218.rawData ++
  Elkies28.K28C219.rawData ++
  Elkies28.K28C220.rawData ++
  Elkies28.K28C221.rawData ++
  Elkies28.K28C222.rawData ++
  Elkies28.K28C223.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C216.rawData_length,
    Elkies28.K28C217.rawData_length,
    Elkies28.K28C218.rawData_length,
    Elkies28.K28C219.rawData_length,
    Elkies28.K28C220.rawData_length,
    Elkies28.K28C221.rawData_length,
    Elkies28.K28C222.rawData_length,
    Elkies28.K28C223.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 43200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C216.rawData_rawColumns,
    Elkies28.K28C217.rawData_rawColumns,
    Elkies28.K28C218.rawData_rawColumns,
    Elkies28.K28C219.rawData_rawColumns,
    Elkies28.K28C220.rawData_rawColumns,
    Elkies28.K28C221.rawData_rawColumns,
    Elkies28.K28C222.rawData_rawColumns,
    Elkies28.K28C223.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N027
