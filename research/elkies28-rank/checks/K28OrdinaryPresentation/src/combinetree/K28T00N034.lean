import K28Special
import raw.K28C272
import raw.K28C273
import raw.K28C274
import raw.K28C275
import raw.K28C276
import raw.K28C277
import raw.K28C278
import raw.K28C279

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N034
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C272.rawData ++
  Elkies28.K28C273.rawData ++
  Elkies28.K28C274.rawData ++
  Elkies28.K28C275.rawData ++
  Elkies28.K28C276.rawData ++
  Elkies28.K28C277.rawData ++
  Elkies28.K28C278.rawData ++
  Elkies28.K28C279.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C272.rawData_length,
    Elkies28.K28C273.rawData_length,
    Elkies28.K28C274.rawData_length,
    Elkies28.K28C275.rawData_length,
    Elkies28.K28C276.rawData_length,
    Elkies28.K28C277.rawData_length,
    Elkies28.K28C278.rawData_length,
    Elkies28.K28C279.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 54400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C272.rawData_rawColumns,
    Elkies28.K28C273.rawData_rawColumns,
    Elkies28.K28C274.rawData_rawColumns,
    Elkies28.K28C275.rawData_rawColumns,
    Elkies28.K28C276.rawData_rawColumns,
    Elkies28.K28C277.rawData_rawColumns,
    Elkies28.K28C278.rawData_rawColumns,
    Elkies28.K28C279.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N034
