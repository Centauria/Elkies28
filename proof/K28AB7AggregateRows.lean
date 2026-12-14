import NonScalar.OrdinaryPiOn
import K28ScalarAllIntervals
import K28Audit.AxiomCheck

/-!
# Reducing all ordinary row relations to the accepted non-scalar aggregate

This is the small, non-terminal bridge between the accepted interval
`Elkies28.NonScalar.OrdinaryPiOn 0 133640` and the real presentation rows.
It imports only `NonScalar.OrdinaryPiOn` (not the huge aggregate module), the
independently proved scalar tail, and the audit checker.  The terminal file
that consumes the accepted aggregate theorem is kept separate, so this module
can be elaborated and audited without building the full non-scalar tree.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Elkies28.K28AB7AggregateRows

noncomputable section

open Elkies28.NonScalar Elkies28.K28OrdinaryPresentation Elkies28.K28ScalarFactorization

/-- The row-vector form of the complete ordinary integer relation statement. -/
theorem ordinaryRows_row_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) (i : Fin 149155) :
    ordinaryPi (FullData.A.row i) = 0 := by
  by_cases hi : i.val < 133640
  · exact hfull i (Nat.zero_le i.val) hi
  · exact ordinaryPi_A_allScalarRows i (Nat.le_of_not_gt hi)

/-- All 149155 actual retained rows are principal ideals, in the `FullData.A i`
form used by the presentation and AB1--AB6 consumers. -/
theorem ordinaryRows_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) (i : Fin 149155) :
    ordinaryPi (FullData.A i) = 0 := by
  simpa only [Matrix.row] using ordinaryRows_row_of_aggregate hfull i

/-- Point-free version of `ordinaryRows_of_aggregate`. -/
theorem ordinaryRows_all_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) :
    ∀ i : Fin 149155, ordinaryPi (FullData.A i) = 0 :=
  fun i => ordinaryRows_of_aggregate hfull i

end

end Elkies28.K28AB7AggregateRows

#print sig Elkies28.K28AB7AggregateRows.ordinaryRows_row_of_aggregate
#print sig Elkies28.K28AB7AggregateRows.ordinaryRows_of_aggregate
#print sig Elkies28.K28AB7AggregateRows.ordinaryRows_all_of_aggregate
assert_axioms_only Elkies28.K28AB7AggregateRows.ordinaryRows_row_of_aggregate
assert_axioms_only Elkies28.K28AB7AggregateRows.ordinaryRows_of_aggregate
assert_axioms_only Elkies28.K28AB7AggregateRows.ordinaryRows_all_of_aggregate
