# AB7: reducing all ordinary rows to the accepted non-scalar aggregate

## Exact statement

The bridge module `proof/K28AB7AggregateRows.lean` proves:

```lean
theorem Elkies28.K28AB7AggregateRows.ordinaryRows_row_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) (i : Fin 149155) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0

theorem Elkies28.K28AB7AggregateRows.ordinaryRows_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) (i : Fin 149155) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0

theorem Elkies28.K28AB7AggregateRows.ordinaryRows_all_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) :
    ∀ i : Fin 149155,
      Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0
```

The only premise is the accepted non-scalar interval `OrdinaryPiOn 0 133640`.
No generation, class-number, cardinality, or integral-index hypothesis is
introduced.

## Proof mechanism

For `i.val < 133640`, the theorem uses `hfull i (Nat.zero_le _) hi`. For the
remaining scalar tail, it uses
`Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows`, already present in
`proof/K28ScalarAllIntervals.lean`. The row-vector form is converted to the
`FullData.A i` form used by AB3--AB6 with `simpa only [Matrix.row]`.

## Verification

New source was elaborated fresh in `.scratch/k28-ab7-build-01`:

```text
lean -j1 -s65536 -M14000 --root proof
  -o .scratch/k28-ab7-build-01/K28AB7AggregateRows.olean
  proof/K28AB7AggregateRows.lean
```

under the existing `RunLimited.py` job-object runner with a 24 GiB limit and
20% CPU hard cap:

```text
PEAK_JOB_BYTES=21234290688
ELAPSED_SECONDS=56.091
RETURN_CODE=0
```

The independent audit file
`research/elkies28-rank/checks/K28ActualClassNumber/AB7AggregateRows/Audit.lean`
was elaborated fresh in `.scratch/k28-ab7-audit-01`:

```text
PEAK_JOB_BYTES=17956585472
ELAPSED_SECONDS=16.546
RETURN_CODE=0
```

Raw `#print sig`, `#print axioms`, and `assert_axioms_only` output for all three
declarations showed the standard axiom set only:

```text
[propext, Classical.choice, Quot.sound]
```

## Cache boundary

This is not a cold build of the non-scalar dependency tree.

- `K28AB7AggregateRows.lean` is newly elaborated.
- `NonScalar.OrdinaryPiOn` was also re-elaborated from this repository's source
  in `.scratch/k28-ab7-deps-03` (`PEAK_JOB_BYTES=17175261184`,
  `ELAPSED_SECONDS=37.704`, exit 0). Its source differs from the B-workspace
  copy only by a trailing blank line.
- The rest of the `NonScalar` closure was taken from B's already-built
  `.lake/build/lib/lean/NonScalar` cache via read-only hard links/junctions in
  `.scratch/k28-ab7-deps-04`; `GeneratedPilotAssembly.lean` was byte-identical
  between the two workspaces. No B files were modified.
- `K28ScalarAllIntervals`, `K28OrdinaryPresentation`, and the core project
  dependencies came from this repository's existing `.lake` cache.
- The huge aggregate module
  `NonScalar.GeneratedAggregates.R000000R133640` is **not** imported by AB7 and
  no aggregate olean was built or available.

## Limits

AB7 does not prove `ordinaryRows_all` unconditionally. It exposes the accepted
non-scalar interval as one visible premise. The terminal consumer that imports
the accepted aggregate theorem and discharges that premise is
`proof/K28AB8AggregateConsumer.lean`; see
`research/elkies28-rank/checks/K28ActualClassNumber/AB8AggregateConsumer/STATUS.md`.
