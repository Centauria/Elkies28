# Bounded primitive Int support kernel

Scope: exact finite sums, generic support/order/coefficient predicates, and packed
selected-row pointers to actual `FullData.A` with small signed matrix entries.
No dense `149155 × 92638` vector, no reconstructed coefficient wrapper and no
`native_decide`.  The component does **not** assert any all-column primitive
relation or completed global coefficient reconstruction.

## Verified API

* `support_complete`: strictly ordered local valid terms plus one **global count**
  imply exact column supports. A missing but locally valid term therefore makes
  the global count fail. `columnSum_eq_full` and `columnZero_eq_full` reduce the
  resulting sparse terms to the finite integer sum over `Fin m`.
* `rawProject_sound`, `row_support_eq` and `row_support_card` bind the retained
  packed projection to actual matrix entries and support cardinalities.
  `rawProject` never invokes `FullData.keep` at an out-of-range column.
* `Term` contains `(selected slot, packed position, signed field, value)`;
  `blockOK` requires canonical packed rows, strict slots, exclusion of row four,
  and direct pointer/arithmetic equality. `bounded_matrix_relation` converts it
  to a finite sum over actual sparse matrix entries. The coefficient is accessed
  from its own `q` table, not replicated as large literals inside incidences.
* `full_selected_column_relation` upgrades one block **assuming its support is
  complete** to `∑ slot : Fin 92638, q slot * selectedA slot j = d * A row4 j`.
  That support hypothesis is substantive, not silently discharged.
* `withRowFour` gives coefficient `-d` at sentinel slot `92638`, disjoint from
  the committed selected rows.

The production module emits `#print sig`, all relevant `#print axioms`, and
`assert_axioms_only` locks. Independent tests repeat the important locks.

## Independent run

From the repository root (or from anywhere, since the script resolves its root):

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File research/elkies28-rank/checks/K28PrimitiveIntSupport/Verify.ps1
powershell -NoProfile -ExecutionPolicy Bypass -File research/elkies28-rank/checks/K28PrimitiveIntSupport/Verify.ps1 -Replay -Columns 4
```

The first command builds `K28PrimitiveIntSupport` and independently compiles
`SmallTests.lean`, `RealProbes.lean`, `AuditTemplate.lean`, `NorthStar.lean`, and
`AugmentedRelation.lean`. The small model has three full column relations and
tests duplicate, descending, wrong-entry, zero-coefficient and omitted-support
rejection. The real probe directly checks a genuine packed entry at selected
row zero and retained column zero, plus rejection of bad pointers, columns,
value, duplicate slots and incomplete-block sum. It deliberately does not claim
a completed bounded primitive relation. `NorthStar.lean` is a checked API expression
whose all-column/local-support premises remain visible.

## Replay and size conclusion

`ReplayFeasibility.py` imports the existing
`checks/K28CRT/ExportPrimitive.py::replay_certificate`, pins the same four input
hashes (matrix, selected row IDs, inactivation tape and Dixon certificate), and
uses the exact local tape operations to recover the integer coefficients.  It
never imports sparse values from generated arithmetic "results". The checked
source matrix is about 18 MB, sparse: only 1,429,902 retained active incidences.
It asserts `q[4] = -d`, all 92,638 selection IDs, full replay gcd one and signed
`q[source-row] * small_matrix_entry` arithmetic. This untrusted Python replay is
explicitly **not** promoted to an all-columns Lean theorem.

Measured replay facts: 78,262 nonzero total coefficients, 14,377 zero selected
coefficients, 1,425,533 tape additions, determinant has 10,711 decimal digits.
The 78,261 selected coefficients need 348,103,034 raw binary magnitude bytes
(838,308,220 decimal characters, excluding minus signs and overhead); the
maximum has 35,588 bits. A specifically measured unsigned-varint encoding,
keeping each coefficient once and recording raw slots/fields/incidences, needs
359,963,326 bytes *including* coefficients. This excludes tree node overhead,
Lean syntax, pointers (positions), proofs, checker compilation and linking.
Consequently a literal full 92,638-column arithmetic certificate is hundreds of
MB, **not a few MB**. It is not exchanged for a smaller generated operation
replayed as trusted code: every alternative externally replayed computation would
require a separately proven constructive kernel and genuine local-operation
proofs, which this component does not assume.

`--columns N` (0 to 16) additionally sums only the first N selected columns,
using the active-row sparse lists and exact huge integers. No dense 92638-wide
row is allocated. This is useful untrusted feasibility evidence and is not a
Lean replacement for compiling the bounded real data through `termOK`.

See the checked file signatures and the parent response for exactly what was
compiled versus what remains an explicit hypothesis or external measurement.
