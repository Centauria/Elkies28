import K28Special
import raw.K28C008
import raw.K28C009
import raw.K28C010
import raw.K28C011
import raw.K28C012
import raw.K28C013
import raw.K28C014
import raw.K28C015

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N001
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C008.rawData ++
  Elkies28.K28C009.rawData ++
  Elkies28.K28C010.rawData ++
  Elkies28.K28C011.rawData ++
  Elkies28.K28C012.rawData ++
  Elkies28.K28C013.rawData ++
  Elkies28.K28C014.rawData ++
  Elkies28.K28C015.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C008.rawData_length,
    Elkies28.K28C009.rawData_length,
    Elkies28.K28C010.rawData_length,
    Elkies28.K28C011.rawData_length,
    Elkies28.K28C012.rawData_length,
    Elkies28.K28C013.rawData_length,
    Elkies28.K28C014.rawData_length,
    Elkies28.K28C015.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 1600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C008.rawData_rawColumns,
    Elkies28.K28C009.rawData_rawColumns,
    Elkies28.K28C010.rawData_rawColumns,
    Elkies28.K28C011.rawData_rawColumns,
    Elkies28.K28C012.rawData_rawColumns,
    Elkies28.K28C013.rawData_rawColumns,
    Elkies28.K28C014.rawData_rawColumns,
    Elkies28.K28C015.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N001
