import K28Special
import raw.K28C144
import raw.K28C145
import raw.K28C146
import raw.K28C147
import raw.K28C148
import raw.K28C149
import raw.K28C150
import raw.K28C151

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N018
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C144.rawData ++
  Elkies28.K28C145.rawData ++
  Elkies28.K28C146.rawData ++
  Elkies28.K28C147.rawData ++
  Elkies28.K28C148.rawData ++
  Elkies28.K28C149.rawData ++
  Elkies28.K28C150.rawData ++
  Elkies28.K28C151.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C144.rawData_length,
    Elkies28.K28C145.rawData_length,
    Elkies28.K28C146.rawData_length,
    Elkies28.K28C147.rawData_length,
    Elkies28.K28C148.rawData_length,
    Elkies28.K28C149.rawData_length,
    Elkies28.K28C150.rawData_length,
    Elkies28.K28C151.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 28800 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C144.rawData_rawColumns,
    Elkies28.K28C145.rawData_rawColumns,
    Elkies28.K28C146.rawData_rawColumns,
    Elkies28.K28C147.rawData_rawColumns,
    Elkies28.K28C148.rawData_rawColumns,
    Elkies28.K28C149.rawData_rawColumns,
    Elkies28.K28C150.rawData_rawColumns,
    Elkies28.K28C151.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N018
