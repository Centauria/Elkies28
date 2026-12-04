import PayloadSortedOnly
import PayloadMinLinear
import PayloadOtherLinear

namespace Elkies28.PayloadSparseRows
open Elkies28.SparseRowCert

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
/-- Any `GF(2)` matrix containing the 15,520 selected literal CSR rows has rank
at least 15,520. This is only a transport theorem, not ingestion of the whole
149155-row matrix and not an Elkies/Selmer rank statement. -/
theorem payload_rank_ge (m : Nat) (M : Matrix (Fin m) (Fin 92638) (ZMod 2))
    (ρ : Fin payloadData.length → Fin m)
    (hM : ∀ i, M.row (ρ i) = supportVec 92638 (payloadData.get i).2) :
    15520 ≤ M.rank := by
  have h := rank_ge_of_sparse_rows M payloadData ρ hM hsorted hmin hpivot hlt
  exact h

#print axioms payload_rank_ge
end Elkies28.PayloadSparseRows
