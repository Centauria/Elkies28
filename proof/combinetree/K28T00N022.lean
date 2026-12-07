import K28Special
import raw.K28C176
import raw.K28C177
import raw.K28C178
import raw.K28C179
import raw.K28C180
import raw.K28C181
import raw.K28C182
import raw.K28C183

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N022
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C176.rawData ++
  Elkies28.K28C177.rawData ++
  Elkies28.K28C178.rawData ++
  Elkies28.K28C179.rawData ++
  Elkies28.K28C180.rawData ++
  Elkies28.K28C181.rawData ++
  Elkies28.K28C182.rawData ++
  Elkies28.K28C183.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C176.rawData_length,
    Elkies28.K28C177.rawData_length,
    Elkies28.K28C178.rawData_length,
    Elkies28.K28C179.rawData_length,
    Elkies28.K28C180.rawData_length,
    Elkies28.K28C181.rawData_length,
    Elkies28.K28C182.rawData_length,
    Elkies28.K28C183.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 35200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C176.rawData_rawColumns,
    Elkies28.K28C177.rawData_rawColumns,
    Elkies28.K28C178.rawData_rawColumns,
    Elkies28.K28C179.rawData_rawColumns,
    Elkies28.K28C180.rawData_rawColumns,
    Elkies28.K28C181.rawData_rawColumns,
    Elkies28.K28C182.rawData_rawColumns,
    Elkies28.K28C183.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N022
