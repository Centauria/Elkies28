import K28Special
import raw.K28C064
import raw.K28C065
import raw.K28C066
import raw.K28C067
import raw.K28C068
import raw.K28C069
import raw.K28C070
import raw.K28C071

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N008
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C064.rawData ++
  Elkies28.K28C065.rawData ++
  Elkies28.K28C066.rawData ++
  Elkies28.K28C067.rawData ++
  Elkies28.K28C068.rawData ++
  Elkies28.K28C069.rawData ++
  Elkies28.K28C070.rawData ++
  Elkies28.K28C071.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C064.rawData_length,
    Elkies28.K28C065.rawData_length,
    Elkies28.K28C066.rawData_length,
    Elkies28.K28C067.rawData_length,
    Elkies28.K28C068.rawData_length,
    Elkies28.K28C069.rawData_length,
    Elkies28.K28C070.rawData_length,
    Elkies28.K28C071.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 12800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C064.rawData_rawColumns,
    Elkies28.K28C065.rawData_rawColumns,
    Elkies28.K28C066.rawData_rawColumns,
    Elkies28.K28C067.rawData_rawColumns,
    Elkies28.K28C068.rawData_rawColumns,
    Elkies28.K28C069.rawData_rawColumns,
    Elkies28.K28C070.rawData_rawColumns,
    Elkies28.K28C071.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N008
