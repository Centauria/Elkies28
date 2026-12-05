import FinalInput
import KrylovData

/-! The Padé and Bézout data are checked on the actual packed observations.
The power-to-shift rewrite is a proved equality, not a native evaluator. -/

namespace Elkies28.FinalProof

open Elkies28.QuotientCircuit

set_option maxRecDepth 80000
set_option maxHeartbeats 40000000

def uCols : List Nat := (List.range d).filter (fun c => KrylovData.uBits.testBit c)

theorem uCols_valid : ∀ c ∈ uCols, c < d := by
  intro c hc
  exact List.mem_range.mp (List.mem_filter.mp hc).1

private theorem pow_eq_shift (k : Nat) : 2 ^ k = 1 <<< k := by
  simp [Nat.shiftLeft_eq]

theorem observation_verified :
    shiftedObservationCodeMod N KrylovData.x uCols = KrylovData.aBits := by
  unfold shiftedObservationCodeMod
  rw [pow_eq_shift]
  decide +kernel

theorem r_size_verified : Nat.size KrylovData.rBits = d + 1 := by decide +kernel

theorem p_size_verified : Nat.size KrylovData.pBits ≤ d := by decide +kernel

theorem pade_verified :
    (KrylovCert.clMul KrylovData.rBits
        (shiftedObservationCodeMod N KrylovData.x uCols) ^^^ KrylovData.pBits) %
      2 ^ N = 0 := by
  rw [observation_verified, pow_eq_shift]
  decide +kernel

theorem bezout_verified :
    KrylovCert.clMul KrylovData.rBits KrylovData.bezoutRBits ^^^
      KrylovCert.clMul KrylovData.pBits KrylovData.bezoutPBits = 1 := by
  decide +kernel

end Elkies28.FinalProof

#print axioms Elkies28.FinalProof.uCols_valid
#print axioms Elkies28.FinalProof.observation_verified
#print axioms Elkies28.FinalProof.r_size_verified
#print axioms Elkies28.FinalProof.p_size_verified
#print axioms Elkies28.FinalProof.pade_verified
#print axioms Elkies28.FinalProof.bezout_verified
