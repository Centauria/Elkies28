import KrylovData.Checks
import KrylovData.Tables.InvClass
import QuotientCircuit

/-! Concrete predicates only.  All of their numerical hypotheses are checked
in the partitioned proof modules, not assumed here. -/

namespace Elkies28.FinalProof

abbrev rows : Nat := KrylovData.rows
abbrev n : Nat := KrylovData.cols
abbrev p : Nat := KrylovData.pivotCount
abbrev d : Nat := KrylovData.d
abbrev q : Nat := KrylovData.dropCount
abbrev N : Nat := KrylovData.shiftedTerms
abbrev depth : Nat := KrylovData.depth

abbrev M : Matrix (Fin rows) (Fin n) (ZMod 2) :=
  FullData.A.map (Int.castRingHom (ZMod 2))

/-- Agreement between the separately packed pivot and inverse-class tables. -/
def pivotAgreementCheck (i : Nat) : Bool :=
  decide (KrylovData.pivot i = KrylovData.invClass i)

def pivotAgreementVerified : Bool := FlatLead.scan pivotAgreementCheck 0 p

/-- The full projected support, decoded from the signed integer CSR. -/
def support (row : Nat) : List Nat :=
  PackedCSR.projectedCols FullData.invCode
    (PackedCSR.decode 131072 32 (FullData.rowCode row))

def rowCertOK (row : Nat) : Bool :=
  decide (row < rows) &&
    PackedCSR.rowOK 92945 131072 32 (FullData.rowCode row) &&
    PackedCSR.covers FullData.keep FullData.invCode
      (PackedCSR.decode 131072 32 (FullData.rowCode row))

/-- Bounds, signed CSR validity and lead in the checked class order. -/
def pivotCheck (i : Nat) : Bool :=
  rowCertOK (KrylovData.pivotRow i) &&
    FlatLead.leadOK i (KrylovData.invClass i) KrylovData.classCode
      (support (KrylovData.pivotRow i))

def residualCheck (c : Nat) : Bool := rowCertOK (KrylovData.residualRow c)

def pivotsVerified : Bool := FlatLead.scan pivotCheck 0 p
def residualsVerified : Bool := FlatLead.scan residualCheck 0 d

abbrev partitionIndexCheck : Nat → Bool :=
  QuotientCircuit.partitionCheck n KrylovData.classCode KrylovData.invClass

end Elkies28.FinalProof
