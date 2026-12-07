import K28TwoLocalRawMatrix
namespace Elkies28.K28TwoLocal.RowOKShards
open Elkies28.FlatLead Elkies28.PackedCSR
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem R085 : scan (fun r => rowOK 92945 131072 32 (FullData.rowCode r)) 85000 1000 = true := by
  decide +kernel
end Elkies28.K28TwoLocal.RowOKShards
