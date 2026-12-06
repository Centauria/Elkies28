import K28Special
import raw.K28C368
import raw.K28C369
import raw.K28C370
import raw.K28C371
import raw.K28C372
import raw.K28C373
import raw.K28C374
import raw.K28C375

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N046
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C368.rawData ++
  Elkies28.K28C369.rawData ++
  Elkies28.K28C370.rawData ++
  Elkies28.K28C371.rawData ++
  Elkies28.K28C372.rawData ++
  Elkies28.K28C373.rawData ++
  Elkies28.K28C374.rawData ++
  Elkies28.K28C375.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C368.rawData_length,
    Elkies28.K28C369.rawData_length,
    Elkies28.K28C370.rawData_length,
    Elkies28.K28C371.rawData_length,
    Elkies28.K28C372.rawData_length,
    Elkies28.K28C373.rawData_length,
    Elkies28.K28C374.rawData_length,
    Elkies28.K28C375.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 73600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C368.rawData_rawColumns,
    Elkies28.K28C369.rawData_rawColumns,
    Elkies28.K28C370.rawData_rawColumns,
    Elkies28.K28C371.rawData_rawColumns,
    Elkies28.K28C372.rawData_rawColumns,
    Elkies28.K28C373.rawData_rawColumns,
    Elkies28.K28C374.rawData_rawColumns,
    Elkies28.K28C375.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N046
