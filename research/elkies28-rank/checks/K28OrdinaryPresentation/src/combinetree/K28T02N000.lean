import combinetree.K28T01N000
import combinetree.K28T01N001
import combinetree.K28T01N002
import combinetree.K28T01N003
import combinetree.K28T01N004
import combinetree.K28T01N005
import combinetree.K28T01N006
import combinetree.K28T01N007

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T02N000
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28T01N000.rawData ++
  Elkies28.K28T01N001.rawData ++
  Elkies28.K28T01N002.rawData ++
  Elkies28.K28T01N003.rawData ++
  Elkies28.K28T01N004.rawData ++
  Elkies28.K28T01N005.rawData ++
  Elkies28.K28T01N006.rawData ++
  Elkies28.K28T01N007.rawData ++
  []

theorem rawData_length : rawData.length = 92945 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28T01N000.rawData_length,
    Elkies28.K28T01N001.rawData_length,
    Elkies28.K28T01N002.rawData_length,
    Elkies28.K28T01N003.rawData_length,
    Elkies28.K28T01N004.rawData_length,
    Elkies28.K28T01N005.rawData_length,
    Elkies28.K28T01N006.rawData_length,
    Elkies28.K28T01N007.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 0 92945 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28T01N000.rawData_rawColumns,
    Elkies28.K28T01N001.rawData_rawColumns,
    Elkies28.K28T01N002.rawData_rawColumns,
    Elkies28.K28T01N003.rawData_rawColumns,
    Elkies28.K28T01N004.rawData_rawColumns,
    Elkies28.K28T01N005.rawData_rawColumns,
    Elkies28.K28T01N006.rawData_rawColumns,
    Elkies28.K28T01N007.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T02N000
