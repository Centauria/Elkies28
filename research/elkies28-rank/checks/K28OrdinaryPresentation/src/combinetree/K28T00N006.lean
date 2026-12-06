import K28Special
import raw.K28C048
import raw.K28C049
import raw.K28C050
import raw.K28C051
import raw.K28C052
import raw.K28C053
import raw.K28C054
import raw.K28C055

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N006
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C048.rawData ++
  Elkies28.K28C049.rawData ++
  Elkies28.K28C050.rawData ++
  Elkies28.K28C051.rawData ++
  Elkies28.K28C052.rawData ++
  Elkies28.K28C053.rawData ++
  Elkies28.K28C054.rawData ++
  Elkies28.K28C055.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C048.rawData_length,
    Elkies28.K28C049.rawData_length,
    Elkies28.K28C050.rawData_length,
    Elkies28.K28C051.rawData_length,
    Elkies28.K28C052.rawData_length,
    Elkies28.K28C053.rawData_length,
    Elkies28.K28C054.rawData_length,
    Elkies28.K28C055.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 9600 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C048.rawData_rawColumns,
    Elkies28.K28C049.rawData_rawColumns,
    Elkies28.K28C050.rawData_rawColumns,
    Elkies28.K28C051.rawData_rawColumns,
    Elkies28.K28C052.rawData_rawColumns,
    Elkies28.K28C053.rawData_rawColumns,
    Elkies28.K28C054.rawData_rawColumns,
    Elkies28.K28C055.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N006
