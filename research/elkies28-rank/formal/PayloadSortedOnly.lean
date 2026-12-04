import PayloadDataOnly
namespace Elkies28.PayloadSparseRows
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem hsorted : (payloadData.map Prod.fst).SortedLT := by
  decide
#print axioms hsorted
end Elkies28.PayloadSparseRows
