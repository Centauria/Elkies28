import K28Special
import raw.K28C464

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N058
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C464.rawData ++
  []

theorem rawData_length : rawData.length = 145 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C464.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 92800 145 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C464.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N058
