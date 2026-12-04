import PayloadDataOnly
namespace Elkies28.PayloadSparseRows
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem hmin : payloadData.Forall
    (fun row => List.Forall (fun c => row.1 ≤ c) row.2) := by
  decide
#print axioms hmin
end Elkies28.PayloadSparseRows
