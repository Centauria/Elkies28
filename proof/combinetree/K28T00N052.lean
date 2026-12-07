import K28Special
import raw.K28C416
import raw.K28C417
import raw.K28C418
import raw.K28C419
import raw.K28C420
import raw.K28C421
import raw.K28C422
import raw.K28C423

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N052
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C416.rawData ++
  Elkies28.K28C417.rawData ++
  Elkies28.K28C418.rawData ++
  Elkies28.K28C419.rawData ++
  Elkies28.K28C420.rawData ++
  Elkies28.K28C421.rawData ++
  Elkies28.K28C422.rawData ++
  Elkies28.K28C423.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C416.rawData_length,
    Elkies28.K28C417.rawData_length,
    Elkies28.K28C418.rawData_length,
    Elkies28.K28C419.rawData_length,
    Elkies28.K28C420.rawData_length,
    Elkies28.K28C421.rawData_length,
    Elkies28.K28C422.rawData_length,
    Elkies28.K28C423.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 83200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C416.rawData_rawColumns,
    Elkies28.K28C417.rawData_rawColumns,
    Elkies28.K28C418.rawData_rawColumns,
    Elkies28.K28C419.rawData_rawColumns,
    Elkies28.K28C420.rawData_rawColumns,
    Elkies28.K28C421.rawData_rawColumns,
    Elkies28.K28C422.rawData_rawColumns,
    Elkies28.K28C423.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N052
