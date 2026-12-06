import K28Special
import raw.K28C336
import raw.K28C337
import raw.K28C338
import raw.K28C339
import raw.K28C340
import raw.K28C341
import raw.K28C342
import raw.K28C343

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N042
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C336.rawData ++
  Elkies28.K28C337.rawData ++
  Elkies28.K28C338.rawData ++
  Elkies28.K28C339.rawData ++
  Elkies28.K28C340.rawData ++
  Elkies28.K28C341.rawData ++
  Elkies28.K28C342.rawData ++
  Elkies28.K28C343.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C336.rawData_length,
    Elkies28.K28C337.rawData_length,
    Elkies28.K28C338.rawData_length,
    Elkies28.K28C339.rawData_length,
    Elkies28.K28C340.rawData_length,
    Elkies28.K28C341.rawData_length,
    Elkies28.K28C342.rawData_length,
    Elkies28.K28C343.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 67200 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C336.rawData_rawColumns,
    Elkies28.K28C337.rawData_rawColumns,
    Elkies28.K28C338.rawData_rawColumns,
    Elkies28.K28C339.rawData_rawColumns,
    Elkies28.K28C340.rawData_rawColumns,
    Elkies28.K28C341.rawData_rawColumns,
    Elkies28.K28C342.rawData_rawColumns,
    Elkies28.K28C343.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N042
