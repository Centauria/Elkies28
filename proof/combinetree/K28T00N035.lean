import K28Special
import raw.K28C280
import raw.K28C281
import raw.K28C282
import raw.K28C283
import raw.K28C284
import raw.K28C285
import raw.K28C286
import raw.K28C287

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N035
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C280.rawData ++
  Elkies28.K28C281.rawData ++
  Elkies28.K28C282.rawData ++
  Elkies28.K28C283.rawData ++
  Elkies28.K28C284.rawData ++
  Elkies28.K28C285.rawData ++
  Elkies28.K28C286.rawData ++
  Elkies28.K28C287.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C280.rawData_length,
    Elkies28.K28C281.rawData_length,
    Elkies28.K28C282.rawData_length,
    Elkies28.K28C283.rawData_length,
    Elkies28.K28C284.rawData_length,
    Elkies28.K28C285.rawData_length,
    Elkies28.K28C286.rawData_length,
    Elkies28.K28C287.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 56000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C280.rawData_rawColumns,
    Elkies28.K28C281.rawData_rawColumns,
    Elkies28.K28C282.rawData_rawColumns,
    Elkies28.K28C283.rawData_rawColumns,
    Elkies28.K28C284.rawData_rawColumns,
    Elkies28.K28C285.rawData_rawColumns,
    Elkies28.K28C286.rawData_rawColumns,
    Elkies28.K28C287.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N035
