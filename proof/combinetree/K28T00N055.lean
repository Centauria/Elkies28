import K28Special
import raw.K28C440
import raw.K28C441
import raw.K28C442
import raw.K28C443
import raw.K28C444
import raw.K28C445
import raw.K28C446
import raw.K28C447

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N055
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C440.rawData ++
  Elkies28.K28C441.rawData ++
  Elkies28.K28C442.rawData ++
  Elkies28.K28C443.rawData ++
  Elkies28.K28C444.rawData ++
  Elkies28.K28C445.rawData ++
  Elkies28.K28C446.rawData ++
  Elkies28.K28C447.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C440.rawData_length,
    Elkies28.K28C441.rawData_length,
    Elkies28.K28C442.rawData_length,
    Elkies28.K28C443.rawData_length,
    Elkies28.K28C444.rawData_length,
    Elkies28.K28C445.rawData_length,
    Elkies28.K28C446.rawData_length,
    Elkies28.K28C447.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 88000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C440.rawData_rawColumns,
    Elkies28.K28C441.rawData_rawColumns,
    Elkies28.K28C442.rawData_rawColumns,
    Elkies28.K28C443.rawData_rawColumns,
    Elkies28.K28C444.rawData_rawColumns,
    Elkies28.K28C445.rawData_rawColumns,
    Elkies28.K28C446.rawData_rawColumns,
    Elkies28.K28C447.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N055
