import K28Special
import raw.K28C080
import raw.K28C081
import raw.K28C082
import raw.K28C083
import raw.K28C084
import raw.K28C085
import raw.K28C086
import raw.K28C087

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28T00N010
open Elkies28.K28Column
noncomputable section

noncomputable def rawData : List Column :=
  Elkies28.K28C080.rawData ++
  Elkies28.K28C081.rawData ++
  Elkies28.K28C082.rawData ++
  Elkies28.K28C083.rawData ++
  Elkies28.K28C084.rawData ++
  Elkies28.K28C085.rawData ++
  Elkies28.K28C086.rawData ++
  Elkies28.K28C087.rawData ++
  []

theorem rawData_length : rawData.length = 1600 := by
  simp only [rawData, List.length_append, List.length_nil,
    Elkies28.K28C080.rawData_length,
    Elkies28.K28C081.rawData_length,
    Elkies28.K28C082.rawData_length,
    Elkies28.K28C083.rawData_length,
    Elkies28.K28C084.rawData_length,
    Elkies28.K28C085.rawData_length,
    Elkies28.K28C086.rawData_length,
    Elkies28.K28C087.rawData_length, Nat.add_zero]

theorem rawData_rawColumns : rawData.map Column.rawColumn = List.range' 16000 1600 := by
  simp only [rawData, List.map_append, List.map_nil,
    Elkies28.K28C080.rawData_rawColumns,
    Elkies28.K28C081.rawData_rawColumns,
    Elkies28.K28C082.rawData_rawColumns,
    Elkies28.K28C083.rawData_rawColumns,
    Elkies28.K28C084.rawData_rawColumns,
    Elkies28.K28C085.rawData_rawColumns,
    Elkies28.K28C086.rawData_rawColumns,
    Elkies28.K28C087.rawData_rawColumns]
  repeat rw [List.range'_append]
  norm_num

end
end Elkies28.K28T00N010
