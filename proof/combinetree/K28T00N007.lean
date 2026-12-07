import K28Special
import raw.K28C056
import raw.K28C057
import raw.K28C058
import raw.K28C059
import raw.K28C060
import raw.K28C061
import raw.K28C062
import raw.K28C063

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N007
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C056.rawData ++
  Elkies28.K28C057.rawData ++
  Elkies28.K28C058.rawData ++
  Elkies28.K28C059.rawData ++
  Elkies28.K28C060.rawData ++
  Elkies28.K28C061.rawData ++
  Elkies28.K28C062.rawData ++
  Elkies28.K28C063.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C056.rawData_length,
    Elkies28.K28C057.rawData_length,
    Elkies28.K28C058.rawData_length,
    Elkies28.K28C059.rawData_length,
    Elkies28.K28C060.rawData_length,
    Elkies28.K28C061.rawData_length,
    Elkies28.K28C062.rawData_length,
    Elkies28.K28C063.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 11200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C056.rawData_rawColumns,
    Elkies28.K28C057.rawData_rawColumns,
    Elkies28.K28C058.rawData_rawColumns,
    Elkies28.K28C059.rawData_rawColumns,
    Elkies28.K28C060.rawData_rawColumns,
    Elkies28.K28C061.rawData_rawColumns,
    Elkies28.K28C062.rawData_rawColumns,
    Elkies28.K28C063.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N007
