import K28TwoLocalData

namespace Elkies28.K28TwoLocal
open Elkies28.PackedCSR Elkies28.FlatLead

/-- Parity of a dot product, computed without constructing any large signed sum. -/
def rawOdd (code bits : Nat) : Bool :=
  (decode 131072 32 code).foldl (fun z e =>
    z ^^ ((odd e.2) && (bits.testBit e.1))) false

/-- One signed raw-row/dot-product parity test, with finite-index conversion made explicit. -/
def evenAt (r t : Nat) : Bool :=
  decide (rawOdd (FullData.rowCode r) (kernelBits ⟨t % 20, Nat.mod_lt _ (by decide)⟩) = false)

/-- All twenty products for one row; the packed row is decoded separately in each product. -/
def evenRow (r : Nat) : Bool :=
  (List.range 20).all (fun t => evenAt r t)

end Elkies28.K28TwoLocal
