import FinalLogic
import KrylovData
import PivotPackets

/-! Check the exact sparse row equations in independent bounded scans. Every
packet is used only to establish a checked equation, not trusted as the output
of an executable pivot solve. -/

namespace Elkies28.FinalProof

open Elkies28.QuotientCircuit

def directState : Nat → Nat :=
  classPacket p d KrylovData.classCode PivotPackets.lookup KrylovData.x

def circuitPivotCheck (i : Nat) : Bool :=
  checkZero (2 * d) (xorRow directState (pivotCols i))

def circuitResidualCheck (c : Nat) : Bool :=
  checkNext (2 * d - 1) (xorRow directState (KrylovData.residualRows c))
    (KrylovData.x c >>> 1)

theorem circuit_of_scans
    (hp : FlatLead.scan circuitPivotCheck 0 p = true)
    (hr : FlatLead.scan circuitResidualCheck 0 d = true) :
    circuitOK p d directState KrylovData.x pivotCols KrylovData.residualRows = true := by
  change (FlatLead.scan circuitPivotCheck 0 p && FlatLead.scan circuitResidualCheck 0 d) = true
  rw [Bool.and_eq_true]
  exact ⟨hp, hr⟩

end Elkies28.FinalProof

#print axioms Elkies28.FinalProof.circuit_of_scans
