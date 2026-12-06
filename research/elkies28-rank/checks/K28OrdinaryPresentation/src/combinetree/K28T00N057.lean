import K28Special
import raw.K28C456
import raw.K28C457
import raw.K28C458
import raw.K28C459
import raw.K28C460
import raw.K28C461
import raw.K28C462
import raw.K28C463

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N057
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C456.rawData ++
  Elkies28.K28C457.rawData ++
  Elkies28.K28C458.rawData ++
  Elkies28.K28C459.rawData ++
  Elkies28.K28C460.rawData ++
  Elkies28.K28C461.rawData ++
  Elkies28.K28C462.rawData ++
  Elkies28.K28C463.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C456.rawData_length,
    Elkies28.K28C457.rawData_length,
    Elkies28.K28C458.rawData_length,
    Elkies28.K28C459.rawData_length,
    Elkies28.K28C460.rawData_length,
    Elkies28.K28C461.rawData_length,
    Elkies28.K28C462.rawData_length,
    Elkies28.K28C463.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 91200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C456.rawData_rawColumns,
    Elkies28.K28C457.rawData_rawColumns,
    Elkies28.K28C458.rawData_rawColumns,
    Elkies28.K28C459.rawData_rawColumns,
    Elkies28.K28C460.rawData_rawColumns,
    Elkies28.K28C461.rawData_rawColumns,
    Elkies28.K28C462.rawData_rawColumns,
    Elkies28.K28C463.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N057
