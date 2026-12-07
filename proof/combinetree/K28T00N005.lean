import K28Special
import raw.K28C040
import raw.K28C041
import raw.K28C042
import raw.K28C043
import raw.K28C044
import raw.K28C045
import raw.K28C046
import raw.K28C047

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N005
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C040.rawData ++
  Elkies28.K28C041.rawData ++
  Elkies28.K28C042.rawData ++
  Elkies28.K28C043.rawData ++
  Elkies28.K28C044.rawData ++
  Elkies28.K28C045.rawData ++
  Elkies28.K28C046.rawData ++
  Elkies28.K28C047.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C040.rawData_length,
    Elkies28.K28C041.rawData_length,
    Elkies28.K28C042.rawData_length,
    Elkies28.K28C043.rawData_length,
    Elkies28.K28C044.rawData_length,
    Elkies28.K28C045.rawData_length,
    Elkies28.K28C046.rawData_length,
    Elkies28.K28C047.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 8000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C040.rawData_rawColumns,
    Elkies28.K28C041.rawData_rawColumns,
    Elkies28.K28C042.rawData_rawColumns,
    Elkies28.K28C043.rawData_rawColumns,
    Elkies28.K28C044.rawData_rawColumns,
    Elkies28.K28C045.rawData_rawColumns,
    Elkies28.K28C046.rawData_rawColumns,
    Elkies28.K28C047.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N005
