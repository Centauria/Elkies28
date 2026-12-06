import K28Special
import raw.K28C448
import raw.K28C449
import raw.K28C450
import raw.K28C451
import raw.K28C452
import raw.K28C453
import raw.K28C454
import raw.K28C455

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N056
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C448.rawData ++
  Elkies28.K28C449.rawData ++
  Elkies28.K28C450.rawData ++
  Elkies28.K28C451.rawData ++
  Elkies28.K28C452.rawData ++
  Elkies28.K28C453.rawData ++
  Elkies28.K28C454.rawData ++
  Elkies28.K28C455.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C448.rawData_length,
    Elkies28.K28C449.rawData_length,
    Elkies28.K28C450.rawData_length,
    Elkies28.K28C451.rawData_length,
    Elkies28.K28C452.rawData_length,
    Elkies28.K28C453.rawData_length,
    Elkies28.K28C454.rawData_length,
    Elkies28.K28C455.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 89600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C448.rawData_rawColumns,
    Elkies28.K28C449.rawData_rawColumns,
    Elkies28.K28C450.rawData_rawColumns,
    Elkies28.K28C451.rawData_rawColumns,
    Elkies28.K28C452.rawData_rawColumns,
    Elkies28.K28C453.rawData_rawColumns,
    Elkies28.K28C454.rawData_rawColumns,
    Elkies28.K28C455.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N056
