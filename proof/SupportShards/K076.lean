import K28TwoLocalSupport
namespace Elkies28.K28TwoLocal.SupportShards
open Elkies28.FlatLead
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem K076 : scan kernelColOK 76000 1000 = true := by decide +kernel
end Elkies28.K28TwoLocal.SupportShards
