import PayloadSparseFinal

open Elkies28.PayloadSparseRows Elkies28.SparseRowCert

namespace Elkies28.PayloadSparseRows.Audit

/-- Literal matrix made from the 15,520 CSR rows selected by first support column. -/
def M : Matrix (Fin payloadData.length) (Fin 92638) (ZMod 2) :=
  fun i => supportVec 92638 (payloadData.get i).2

set_option maxRecDepth 1000000 in
example : payloadData.length = 15520 := by decide

example : 15520 ≤ M.rank :=
  payload_rank_ge payloadData.length M id (fun _ => rfl)

#print axioms Elkies28.PayloadSparseRows.Audit.M
#print axioms Elkies28.PayloadSparseRows.payload_rank_ge
#print axioms Elkies28.PayloadSparseRows.hsorted
#print axioms Elkies28.PayloadSparseRows.hmin
#print axioms Elkies28.PayloadSparseRows.hpivot
#print axioms Elkies28.PayloadSparseRows.hlt
#print axioms Elkies28.SparseRowCert.rank_ge_of_sparse_rows

end Elkies28.PayloadSparseRows.Audit
