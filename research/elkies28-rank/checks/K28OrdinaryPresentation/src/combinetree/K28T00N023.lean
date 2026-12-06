import K28Special
import raw.K28C184
import raw.K28C185
import raw.K28C186
import raw.K28C187
import raw.K28C188
import raw.K28C189
import raw.K28C190
import raw.K28C191

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N023
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C184.rawData ++
  Elkies28.K28C185.rawData ++
  Elkies28.K28C186.rawData ++
  Elkies28.K28C187.rawData ++
  Elkies28.K28C188.rawData ++
  Elkies28.K28C189.rawData ++
  Elkies28.K28C190.rawData ++
  Elkies28.K28C191.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C184.rawData_length,
    Elkies28.K28C185.rawData_length,
    Elkies28.K28C186.rawData_length,
    Elkies28.K28C187.rawData_length,
    Elkies28.K28C188.rawData_length,
    Elkies28.K28C189.rawData_length,
    Elkies28.K28C190.rawData_length,
    Elkies28.K28C191.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 36800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C184.rawData_rawColumns,
    Elkies28.K28C185.rawData_rawColumns,
    Elkies28.K28C186.rawData_rawColumns,
    Elkies28.K28C187.rawData_rawColumns,
    Elkies28.K28C188.rawData_rawColumns,
    Elkies28.K28C189.rawData_rawColumns,
    Elkies28.K28C190.rawData_rawColumns,
    Elkies28.K28C191.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N023
