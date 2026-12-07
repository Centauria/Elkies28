import K28Special
import raw.K28C248
import raw.K28C249
import raw.K28C250
import raw.K28C251
import raw.K28C252
import raw.K28C253
import raw.K28C254
import raw.K28C255

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N031
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C248.rawData ++
  Elkies28.K28C249.rawData ++
  Elkies28.K28C250.rawData ++
  Elkies28.K28C251.rawData ++
  Elkies28.K28C252.rawData ++
  Elkies28.K28C253.rawData ++
  Elkies28.K28C254.rawData ++
  Elkies28.K28C255.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C248.rawData_length,
    Elkies28.K28C249.rawData_length,
    Elkies28.K28C250.rawData_length,
    Elkies28.K28C251.rawData_length,
    Elkies28.K28C252.rawData_length,
    Elkies28.K28C253.rawData_length,
    Elkies28.K28C254.rawData_length,
    Elkies28.K28C255.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 49600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C248.rawData_rawColumns,
    Elkies28.K28C249.rawData_rawColumns,
    Elkies28.K28C250.rawData_rawColumns,
    Elkies28.K28C251.rawData_rawColumns,
    Elkies28.K28C252.rawData_rawColumns,
    Elkies28.K28C253.rawData_rawColumns,
    Elkies28.K28C254.rawData_rawColumns,
    Elkies28.K28C255.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N031
