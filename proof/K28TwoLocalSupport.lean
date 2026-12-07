import K28TwoLocalScan
import FullData.ExactChecks

namespace Elkies28.K28TwoLocal
open Elkies28.PackedCSR

/-- Every set bit of every packed kernel vector must lie in an admitted signed-input column. -/
def kernelColOK (c : Nat) : Bool :=
  (List.range 20).all (fun t =>
    (!(kernelBits ⟨t % 20, Nat.mod_lt _ (by decide)⟩).testBit c) ||
      FullData.ExactInput.allowed c)

/-- Admitted columns have a literal retained column with the checked raw index. -/
lemma exists_keep_of_allowed {c : Nat} (hc : c < 92945)
    (ha : FullData.ExactInput.allowed c = true) :
    ∃ j : Fin 92638, (FullData.keep j).val = c := by
  have h := Elkies28.FlatLead.scan_fin FullData.ExactChecks.exact_round_trip_all ⟨c, hc⟩
  simp only [FullData.ExactInput.roundTripCheck, ha, ite_true,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨FullData.invCode c, h.1⟩, h.2⟩

end Elkies28.K28TwoLocal
