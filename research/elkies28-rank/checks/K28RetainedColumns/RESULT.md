# Retained-column indexing and exact signed zero-column deletion

## Result

This component closes the **global indexing part** of the ordinary K28 presentation,
using the accepted `RawMatrixCertificate` objects rather than a replacement matrix or
an assumed enumeration.

The endpoint is [`src/K28RetainedColumns.lean`](src/K28RetainedColumns.lean).
Its main results are:

- `keep_exact_integer`: for every original `c : Fin 92945`, membership in
  `Set.range FullData.keep` is equivalent to a nonzero entry in an actual signed
  integer raw row. This strengthens the accepted parity-only `FullData.keep_exact`.
- `keep_strictMono` and `retainedOrderIso : Fin 92638 ≃o Set.range FullData.keep`:
  the existing retained indices are literally the increasing original-column indices.
- `rawRow_eq_zero_extend`: every one of the 149155 signed rows is exactly the zero
  extension of its retained `FullData.A` row; no entry or row order is changed.
- `dropped : Fin 307 → Fin 92945` is an explicitly checked enumeration with a
  checked inverse. `dropped_range_exact` identifies its range with the complement
  of `Set.range FullData.keep`.
- `dropped_column_zero` and `zero_column_mem_dropped`: the dropped columns are
  exactly the original columns which vanish in every actual signed row.
- `zero_columns_exact`, `droppedZeroEquiv`, and `deleted_zero_column_card`: the
  zero-column set is precisely the typed dropped range and its cardinality is 307.
- `keep_at_first_deletion` and `dropped_first` certify the first deletion boundary:
  retained 41781 maps to original 41781, retained 41782 maps to original 41783,
  and dropped zero maps to original 41782.

The new all-entry audit visits all 149155 packed rows and all packed nonzero
entries. This is necessary: the accepted parity range theorem alone would not
exclude an omitted column supported only by even valuations. The independent CSR
audit finds 2,848,019 nonzero integer entries, 92,638 integer-active columns, and
no even-only active column; the Lean statement proves the corresponding fact on
the accepted packed Lean payload itself.

## Scope boundary

This is **not** ordinary class generation, a maximal-order prime construction, an
all-row principal-ideal/class relation proof, a class-number computation, or
integral-kernel exactness. It introduces no `ordinaryPi`, `ordinaryPrime`, or class
presentation substitute. It supplies the global original/retained indexing and
zero-deletion layer needed by those separate components.

The accepted `FullData.A` is the genuine signed raw matrix projection. The new
proof does not infer integral relations from its mod-two rank, and makes no curve
rank, `dim W = 2`, `g_S`, or final rank claim.

## Verification

Fresh serial pinned-Lean replay: **164/164 modules rc=0**, **187/187 original axiom
reports standard-only** (`propext`, `Classical.choice`, `Quot.sound`). See
[`VERIFICATION.md`](VERIFICATION.md), [`verification/run1/status.tsv`](verification/run1/status.tsv),
and [`verification/run1/axioms.json`](verification/run1/axioms.json).
