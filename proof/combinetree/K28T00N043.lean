import K28Special
import raw.K28C344
import raw.K28C345
import raw.K28C346
import raw.K28C347
import raw.K28C348
import raw.K28C349
import raw.K28C350
import raw.K28C351

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N043
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C344.rawData ++
  Elkies28.K28C345.rawData ++
  Elkies28.K28C346.rawData ++
  Elkies28.K28C347.rawData ++
  Elkies28.K28C348.rawData ++
  Elkies28.K28C349.rawData ++
  Elkies28.K28C350.rawData ++
  Elkies28.K28C351.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C344.rawData_length,
    Elkies28.K28C345.rawData_length,
    Elkies28.K28C346.rawData_length,
    Elkies28.K28C347.rawData_length,
    Elkies28.K28C348.rawData_length,
    Elkies28.K28C349.rawData_length,
    Elkies28.K28C350.rawData_length,
    Elkies28.K28C351.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 68800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C344.rawData_rawColumns,
    Elkies28.K28C345.rawData_rawColumns,
    Elkies28.K28C346.rawData_rawColumns,
    Elkies28.K28C347.rawData_rawColumns,
    Elkies28.K28C348.rawData_rawColumns,
    Elkies28.K28C349.rawData_rawColumns,
    Elkies28.K28C350.rawData_rawColumns,
    Elkies28.K28C351.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N043
