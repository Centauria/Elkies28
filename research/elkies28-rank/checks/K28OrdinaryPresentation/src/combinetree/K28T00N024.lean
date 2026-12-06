import K28Special
import raw.K28C192
import raw.K28C193
import raw.K28C194
import raw.K28C195
import raw.K28C196
import raw.K28C197
import raw.K28C198
import raw.K28C199

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N024
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C192.rawData ++
  Elkies28.K28C193.rawData ++
  Elkies28.K28C194.rawData ++
  Elkies28.K28C195.rawData ++
  Elkies28.K28C196.rawData ++
  Elkies28.K28C197.rawData ++
  Elkies28.K28C198.rawData ++
  Elkies28.K28C199.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C192.rawData_length,
    Elkies28.K28C193.rawData_length,
    Elkies28.K28C194.rawData_length,
    Elkies28.K28C195.rawData_length,
    Elkies28.K28C196.rawData_length,
    Elkies28.K28C197.rawData_length,
    Elkies28.K28C198.rawData_length,
    Elkies28.K28C199.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 38400 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C192.rawData_rawColumns,
    Elkies28.K28C193.rawData_rawColumns,
    Elkies28.K28C194.rawData_rawColumns,
    Elkies28.K28C195.rawData_rawColumns,
    Elkies28.K28C196.rawData_rawColumns,
    Elkies28.K28C197.rawData_rawColumns,
    Elkies28.K28C198.rawData_rawColumns,
    Elkies28.K28C199.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N024
