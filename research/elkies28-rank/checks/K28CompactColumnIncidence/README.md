# Compact exact sparse incidence checker

Run `sh replay.sh` from any working directory. Existing pinned Lean 4.36.0 /
Mathlib and Python 3.12 are used; no native_decide or runtime compiler plugin is
used.

`SparseIncident` keeps one `(slot, position, field)` per entry.  The soundness
theorem expands to the existing `K28PrimitiveIntSupport.Term` and proves its
`termOK`; `sparseColumnOK` explicitly checks `q slot ≠ 0`, so a nonzero signed
field cannot hide a zero coefficient.  The sum is arbitrary-precision `Int` and
covers exactly the listed incidences. It is not a validator-side tabulated product.

`compact_column_relation` still requires the explicit equality of the event
list slots with `columnSupport`.  Existing `support_complete` provides one
global count-based route; no fabricated count, duplicate elimination, omission,
or sampling shortcut is added here.

## NOT YET

No concrete `q = c_B` or numerical determinant is instantiated. There is no
new global index, class number, full odd-primary structure theorem or hrows/hpi.
