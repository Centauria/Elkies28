# Bounded primitive integer support: PASS, full primitive NOT YET

## New checked kernel declarations

`proof/K28PrimitiveIntSupport.lean` defines public `support_complete`,
`columnSum_eq_full`, `columnZero_eq_full`, `rawProject_sound`, `row_support_eq`,
`row_support_card`, `block_columnOK`, `bounded_matrix_relation`,
`full_selected_column_relation`, `selectedLiteral_ne_rowFour`, `withRowFour_selected`,
and `withRowFour_rowFour`.

The central exact-zero theorem retains support completion as an explicit input:

```lean
Elkies28.K28PrimitiveIntSupport.full_selected_column_relation {q : Nat → Int}
    {column : Nat} {ts : List Term} {det : Int}
    (h : blockOK q column ts det = true)
    (hfull : (((ts.map sparseTerm).map Prod.fst).toFinset =
      columnSupport 92638 q (actualA · column))) :
    (∑ slot : Fin 92638, q slot.val * actualA slot.val column) =
      det * actualA 92638 column
```

`support_complete` takes an exact global cardinality equality. A local ordered
term list that omits a valid incidence cannot satisfy the count. This is checked
by an omitted-support negative control, not overstated as a sampled-element
proof. `row_support_eq` binds the retained sparse packed rows to actual
`FullData.A`; `Term` points directly to a packed entry and its local signed
value. `withRowFour` adjoins a `-d` coefficient at sentinel slot 92638; row four
is genuinely disjoint from `K28SelectedRowLiteralData.selectedLiteral`, not an
assumed different name for a selected row.

The module has explicit `#print sig` and raw `#print axioms` output and
`assert_axioms_only` for every new public theorem. Only the allowed axioms
`propext`, `Classical.choice`, and `Quot.sound` occur. No `sorry`, `admit`,
`native_decide`, `opaque`, `unsafe`, custom axiom, or `implemented_by` is used.

## Root independent replay

- `pwsh-f2328d86f60a40eb`, UTC 2026-12-13T04:18:22.3193833Z–04:19:52.5449968Z,
  exit 0: full `Verify.ps1` Lean build, raw signatures/axioms, and all five
  consumers. Transcript: `.scratch/k28-primitive-int-support-root-01.txt`.
- `pwsh-b2bb376e56f440fc`, UTC 2026-12-13T04:23:15.4530171Z–04:28:04.8062580Z, exit 0:
  `.scratch/k28-primitive-int-support-root-02.txt`; repeats the Lean checks and
  fresh primitive reconstruction plus the first four exact sparse columns.

Scripts use existing CPython 3.12 and the pinned Lean 4.36.0/Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 installation. `.lake/build` remains
outside Git. The public child had already built the production declaration;
the root's no-`error` compile accepts that object and re-elaborates the audit
and counterexample consumers. It is not called a fresh whole-project build.
The independent four-column Python replay uses 1,429,902 sparse active incidences
and arbitrary-precision coefficients, without an enormous dense matrix.
No separate whole-process physical peak memory is claimed for these runs.

## Scope of the external arithmetic

The exact source matrix, selected IDs, unit-operation tape and Dixon payload
have the existing pinned hashes. The independent producer replays signed integer
operations, verifies all nonzero selected coefficients are reconstructed, and
checks a small exact set of columns. Those external zero relations are evidence
about the real data, not a fabricated Lean `Term` table or a hidden structure
field.

Actual measured coefficient magnitudes total **348,103,034 binary bytes**.
The specifically described balanced sparse unsigned-varint encoding uses
**359,963,326 bytes**, including 1,429,902 active incidences and coefficient
magnitudes but excluding tree pointers, positions, Lean syntax and proofs.
So this component does not pretend that a few-megabyte literal full relation is
available. There are 78,261 nonzero selected coefficients, maximal bit length
35,588, and a denominator with 10,711 decimal digits; see
`ReplayFeasibility.py` for the precise bit/byte counters. No claim converts the
large exact data into a trusted generated program shortcut.

## NOT YET

This bounded kernel does not supply all 92,638 local relation checks, the global
incidence count, the nonzero determinant, or the strict selected-minor bound.
It therefore does not derive `Nat.card(V/R)=2^20`, complete odd-primary
presentation, the ordinary class number, or `hrows/hpi`. The externally exact
minor arithmetic is separately packaged at `K28GlobalIndex/ExactIntegerMinor`;
its receipt is not a new second determinant or a Lean parameter inserted here.
No red project proof-flow node is promoted by this bounded support component.
