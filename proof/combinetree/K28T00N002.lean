import K28Special
import raw.K28C016
import raw.K28C017
import raw.K28C018
import raw.K28C019
import raw.K28C020
import raw.K28C021
import raw.K28C022
import raw.K28C023

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N002
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C016.rawData ++
  Elkies28.K28C017.rawData ++
  Elkies28.K28C018.rawData ++
  Elkies28.K28C019.rawData ++
  Elkies28.K28C020.rawData ++
  Elkies28.K28C021.rawData ++
  Elkies28.K28C022.rawData ++
  Elkies28.K28C023.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C016.rawData_length,
    Elkies28.K28C017.rawData_length,
    Elkies28.K28C018.rawData_length,
    Elkies28.K28C019.rawData_length,
    Elkies28.K28C020.rawData_length,
    Elkies28.K28C021.rawData_length,
    Elkies28.K28C022.rawData_length,
    Elkies28.K28C023.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 3200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C016.rawData_rawColumns,
    Elkies28.K28C017.rawData_rawColumns,
    Elkies28.K28C018.rawData_rawColumns,
    Elkies28.K28C019.rawData_rawColumns,
    Elkies28.K28C020.rawData_rawColumns,
    Elkies28.K28C021.rawData_rawColumns,
    Elkies28.K28C022.rawData_rawColumns,
    Elkies28.K28C023.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N002
