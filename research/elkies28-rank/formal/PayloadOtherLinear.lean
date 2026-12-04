import PayloadDataOnly
namespace Elkies28.PayloadSparseRows
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem hpivot : payloadData.Forall (fun row => row.1 ∈ row.2) := by
  decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem hlt : payloadData.Forall (fun row => row.1 < 92638) := by
  decide
#print axioms hpivot
#print axioms hlt
end Elkies28.PayloadSparseRows
