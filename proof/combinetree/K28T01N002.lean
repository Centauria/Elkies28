import combinetree.K28T00N016
import combinetree.K28T00N017
import combinetree.K28T00N018
import combinetree.K28T00N019
import combinetree.K28T00N020
import combinetree.K28T00N021
import combinetree.K28T00N022
import combinetree.K28T00N023

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T01N002
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28T00N016.rawData ++
  Elkies28.K28T00N017.rawData ++
  Elkies28.K28T00N018.rawData ++
  Elkies28.K28T00N019.rawData ++
  Elkies28.K28T00N020.rawData ++
  Elkies28.K28T00N021.rawData ++
  Elkies28.K28T00N022.rawData ++
  Elkies28.K28T00N023.rawData ++
  []

theorem rawData_length : rawData.length = 12800 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28T00N016.rawData_length,
    Elkies28.K28T00N017.rawData_length,
    Elkies28.K28T00N018.rawData_length,
    Elkies28.K28T00N019.rawData_length,
    Elkies28.K28T00N020.rawData_length,
    Elkies28.K28T00N021.rawData_length,
    Elkies28.K28T00N022.rawData_length,
    Elkies28.K28T00N023.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 25600 12800 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28T00N016.rawData_rawColumns,
    Elkies28.K28T00N017.rawData_rawColumns,
    Elkies28.K28T00N018.rawData_rawColumns,
    Elkies28.K28T00N019.rawData_rawColumns,
    Elkies28.K28T00N020.rawData_rawColumns,
    Elkies28.K28T00N021.rawData_rawColumns,
    Elkies28.K28T00N022.rawData_rawColumns,
    Elkies28.K28T00N023.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T01N002
