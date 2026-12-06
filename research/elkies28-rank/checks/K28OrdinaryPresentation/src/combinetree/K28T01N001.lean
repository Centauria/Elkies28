import combinetree.K28T00N008
import combinetree.K28T00N009
import combinetree.K28T00N010
import combinetree.K28T00N011
import combinetree.K28T00N012
import combinetree.K28T00N013
import combinetree.K28T00N014
import combinetree.K28T00N015

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T01N001
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28T00N008.rawData ++
  Elkies28.K28T00N009.rawData ++
  Elkies28.K28T00N010.rawData ++
  Elkies28.K28T00N011.rawData ++
  Elkies28.K28T00N012.rawData ++
  Elkies28.K28T00N013.rawData ++
  Elkies28.K28T00N014.rawData ++
  Elkies28.K28T00N015.rawData ++
  []

theorem rawData_length : rawData.length = 12800 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28T00N008.rawData_length,
    Elkies28.K28T00N009.rawData_length,
    Elkies28.K28T00N010.rawData_length,
    Elkies28.K28T00N011.rawData_length,
    Elkies28.K28T00N012.rawData_length,
    Elkies28.K28T00N013.rawData_length,
    Elkies28.K28T00N014.rawData_length,
    Elkies28.K28T00N015.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 12800 12800 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28T00N008.rawData_rawColumns,
    Elkies28.K28T00N009.rawData_rawColumns,
    Elkies28.K28T00N010.rawData_rawColumns,
    Elkies28.K28T00N011.rawData_rawColumns,
    Elkies28.K28T00N012.rawData_rawColumns,
    Elkies28.K28T00N013.rawData_rawColumns,
    Elkies28.K28T00N014.rawData_rawColumns,
    Elkies28.K28T00N015.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T01N001
