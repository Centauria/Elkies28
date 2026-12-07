import K28Special
import raw.K28C208
import raw.K28C209
import raw.K28C210
import raw.K28C211
import raw.K28C212
import raw.K28C213
import raw.K28C214
import raw.K28C215

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N026
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C208.rawData ++
  Elkies28.K28C209.rawData ++
  Elkies28.K28C210.rawData ++
  Elkies28.K28C211.rawData ++
  Elkies28.K28C212.rawData ++
  Elkies28.K28C213.rawData ++
  Elkies28.K28C214.rawData ++
  Elkies28.K28C215.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C208.rawData_length,
    Elkies28.K28C209.rawData_length,
    Elkies28.K28C210.rawData_length,
    Elkies28.K28C211.rawData_length,
    Elkies28.K28C212.rawData_length,
    Elkies28.K28C213.rawData_length,
    Elkies28.K28C214.rawData_length,
    Elkies28.K28C215.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 41600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C208.rawData_rawColumns,
    Elkies28.K28C209.rawData_rawColumns,
    Elkies28.K28C210.rawData_rawColumns,
    Elkies28.K28C211.rawData_rawColumns,
    Elkies28.K28C212.rawData_rawColumns,
    Elkies28.K28C213.rawData_rawColumns,
    Elkies28.K28C214.rawData_rawColumns,
    Elkies28.K28C215.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N026
