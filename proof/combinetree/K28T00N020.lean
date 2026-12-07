import K28Special
import raw.K28C160
import raw.K28C161
import raw.K28C162
import raw.K28C163
import raw.K28C164
import raw.K28C165
import raw.K28C166
import raw.K28C167

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N020
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C160.rawData ++
  Elkies28.K28C161.rawData ++
  Elkies28.K28C162.rawData ++
  Elkies28.K28C163.rawData ++
  Elkies28.K28C164.rawData ++
  Elkies28.K28C165.rawData ++
  Elkies28.K28C166.rawData ++
  Elkies28.K28C167.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C160.rawData_length,
    Elkies28.K28C161.rawData_length,
    Elkies28.K28C162.rawData_length,
    Elkies28.K28C163.rawData_length,
    Elkies28.K28C164.rawData_length,
    Elkies28.K28C165.rawData_length,
    Elkies28.K28C166.rawData_length,
    Elkies28.K28C167.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 32000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C160.rawData_rawColumns,
    Elkies28.K28C161.rawData_rawColumns,
    Elkies28.K28C162.rawData_rawColumns,
    Elkies28.K28C163.rawData_rawColumns,
    Elkies28.K28C164.rawData_rawColumns,
    Elkies28.K28C165.rawData_rawColumns,
    Elkies28.K28C166.rawData_rawColumns,
    Elkies28.K28C167.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N020
