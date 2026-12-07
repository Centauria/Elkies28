import combinetree.K28T00N048
import combinetree.K28T00N049
import combinetree.K28T00N050
import combinetree.K28T00N051
import combinetree.K28T00N052
import combinetree.K28T00N053
import combinetree.K28T00N054
import combinetree.K28T00N055

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T01N006
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28T00N048.rawData ++
  Elkies28.K28T00N049.rawData ++
  Elkies28.K28T00N050.rawData ++
  Elkies28.K28T00N051.rawData ++
  Elkies28.K28T00N052.rawData ++
  Elkies28.K28T00N053.rawData ++
  Elkies28.K28T00N054.rawData ++
  Elkies28.K28T00N055.rawData ++
  []

theorem rawData_length : rawData.length = 12800 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28T00N048.rawData_length,
    Elkies28.K28T00N049.rawData_length,
    Elkies28.K28T00N050.rawData_length,
    Elkies28.K28T00N051.rawData_length,
    Elkies28.K28T00N052.rawData_length,
    Elkies28.K28T00N053.rawData_length,
    Elkies28.K28T00N054.rawData_length,
    Elkies28.K28T00N055.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 76800 12800 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28T00N048.rawData_rawColumns,
    Elkies28.K28T00N049.rawData_rawColumns,
    Elkies28.K28T00N050.rawData_rawColumns,
    Elkies28.K28T00N051.rawData_rawColumns,
    Elkies28.K28T00N052.rawData_rawColumns,
    Elkies28.K28T00N053.rawData_rawColumns,
    Elkies28.K28T00N054.rawData_rawColumns,
    Elkies28.K28T00N055.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T01N006
