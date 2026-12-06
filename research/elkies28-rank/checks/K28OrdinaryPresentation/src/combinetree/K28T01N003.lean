import combinetree.K28T00N024
import combinetree.K28T00N025
import combinetree.K28T00N026
import combinetree.K28T00N027
import combinetree.K28T00N028
import combinetree.K28T00N029
import combinetree.K28T00N030
import combinetree.K28T00N031

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T01N003
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28T00N024.rawData ++
  Elkies28.K28T00N025.rawData ++
  Elkies28.K28T00N026.rawData ++
  Elkies28.K28T00N027.rawData ++
  Elkies28.K28T00N028.rawData ++
  Elkies28.K28T00N029.rawData ++
  Elkies28.K28T00N030.rawData ++
  Elkies28.K28T00N031.rawData ++
  []

theorem rawData_length : rawData.length = 12800 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28T00N024.rawData_length,
    Elkies28.K28T00N025.rawData_length,
    Elkies28.K28T00N026.rawData_length,
    Elkies28.K28T00N027.rawData_length,
    Elkies28.K28T00N028.rawData_length,
    Elkies28.K28T00N029.rawData_length,
    Elkies28.K28T00N030.rawData_length,
    Elkies28.K28T00N031.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 38400 12800 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28T00N024.rawData_rawColumns,
    Elkies28.K28T00N025.rawData_rawColumns,
    Elkies28.K28T00N026.rawData_rawColumns,
    Elkies28.K28T00N027.rawData_rawColumns,
    Elkies28.K28T00N028.rawData_rawColumns,
    Elkies28.K28T00N029.rawData_rawColumns,
    Elkies28.K28T00N030.rawData_rawColumns,
    Elkies28.K28T00N031.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T01N003
