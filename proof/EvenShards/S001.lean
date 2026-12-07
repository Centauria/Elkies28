import K28TwoLocalScan

namespace Elkies28.K28TwoLocal.EvenShards
open Elkies28.FlatLead

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem S001 : scan evenRow 1000 1000 = true := by decide +kernel

end Elkies28.K28TwoLocal.EvenShards
