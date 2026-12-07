import K28Special
import raw.K28C304
import raw.K28C305
import raw.K28C306
import raw.K28C307
import raw.K28C308
import raw.K28C309
import raw.K28C310
import raw.K28C311

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N038
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C304.rawData ++
  Elkies28.K28C305.rawData ++
  Elkies28.K28C306.rawData ++
  Elkies28.K28C307.rawData ++
  Elkies28.K28C308.rawData ++
  Elkies28.K28C309.rawData ++
  Elkies28.K28C310.rawData ++
  Elkies28.K28C311.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C304.rawData_length,
    Elkies28.K28C305.rawData_length,
    Elkies28.K28C306.rawData_length,
    Elkies28.K28C307.rawData_length,
    Elkies28.K28C308.rawData_length,
    Elkies28.K28C309.rawData_length,
    Elkies28.K28C310.rawData_length,
    Elkies28.K28C311.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 60800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C304.rawData_rawColumns,
    Elkies28.K28C305.rawData_rawColumns,
    Elkies28.K28C306.rawData_rawColumns,
    Elkies28.K28C307.rawData_rawColumns,
    Elkies28.K28C308.rawData_rawColumns,
    Elkies28.K28C309.rawData_rawColumns,
    Elkies28.K28C310.rawData_rawColumns,
    Elkies28.K28C311.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N038
