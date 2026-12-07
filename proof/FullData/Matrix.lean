import FullData.ProjectionChecks

namespace FullData
open Elkies28.PackedCSR
open Elkies28.FlatLead

def keep (j : Fin 92638) : Fin 92945 :=
  ⟨keepCode j.val, (ProjectionChecksPPV1.checkedKeepDirect j).1⟩

theorem inv_keep (j : Fin 92638) : invCode (keep j).val = j.val :=
  (ProjectionChecksPPV1.checkedKeepDirect j).2

theorem keep_injective : Function.Injective keep :=
  ProjectionChecksPPV1.keep_injective_direct

/-- Exact projection of the signed 149155 × 92945 integer CSR matrix. -/
def A : Matrix (Fin 149155) (Fin 92638) ℤ :=
  project 131072 32 rowCode keep

#print axioms ProjectionChecksPPV1.checkedKeepDirect
#print axioms inv_keep
#print axioms keep_injective

end FullData
