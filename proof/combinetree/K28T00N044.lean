import K28Special
import raw.K28C352
import raw.K28C353
import raw.K28C354
import raw.K28C355
import raw.K28C356
import raw.K28C357
import raw.K28C358
import raw.K28C359

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N044
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C352.rawData ++
  Elkies28.K28C353.rawData ++
  Elkies28.K28C354.rawData ++
  Elkies28.K28C355.rawData ++
  Elkies28.K28C356.rawData ++
  Elkies28.K28C357.rawData ++
  Elkies28.K28C358.rawData ++
  Elkies28.K28C359.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C352.rawData_length,
    Elkies28.K28C353.rawData_length,
    Elkies28.K28C354.rawData_length,
    Elkies28.K28C355.rawData_length,
    Elkies28.K28C356.rawData_length,
    Elkies28.K28C357.rawData_length,
    Elkies28.K28C358.rawData_length,
    Elkies28.K28C359.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 70400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C352.rawData_rawColumns,
    Elkies28.K28C353.rawData_rawColumns,
    Elkies28.K28C354.rawData_rawColumns,
    Elkies28.K28C355.rawData_rawColumns,
    Elkies28.K28C356.rawData_rawColumns,
    Elkies28.K28C357.rawData_rawColumns,
    Elkies28.K28C358.rawData_rawColumns,
    Elkies28.K28C359.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N044
