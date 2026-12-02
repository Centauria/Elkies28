# Coordinator verification record

`smx5q390f/m6` direction d1 was accepted as an integral finite-chain Selmer
component, after reviewing both new main statements and the entire induction.

The supplied R39 file is byte-identical to the accepted
`SelmerOrbitDeletion/SelmerOrbitDeletion.lean`, including its documented source
hash `e85d344ccfe4a1fe9eec4417ef43b16a9964174a1190b385ec46756cb7d36a97`.

## Independent replay

```sh
bash .scratch/dk-sw-smx5q390f-m6-review/replay.sh
```

The frozen replay exited **0**. The script's three actual compilation intervals
totalled about 8 seconds (after waiting for the shared compilation lock). It
rebuilt R39, `SelmerMultipleOrbitDeletion.lean` and `Inspect.lean`, and inspected
both new expanded signatures. It checked the pinned Lean 4.36/Mathlib/
DedekindZeta toolchain and recorded all source hashes and revisions.

The axiom checker counted 8 R39 reports, 2 new-theorem reports and 2 inspection
reports (12 total), all restricted to `propext`, `Classical.choice` and
`Quot.sound`. The source has no `sorry`, `admit`, custom axiom, `opaque`,
`unsafe`, or `native_decide`. Logs and the source manifests are retained in
`build/` and `Sources.sha256`.

The replay script was moved to an independent frozen directory; only its ROOT
computation was changed to use `git -C ... rev-parse --show-toplevel`. The
R39 source is explicitly reused, not counted as new mathematics.

## Statement checks

The dependent `ι`, generators and exact relation matrices are indeed supplied
at every stage for the actual `S (k+1)` Selmer module. All orbit representatives,
stabilizer generators and presentations live over `Fin n`, so a constant tail
may be chosen without inventing unused nonempty removed sets. The induction
generalizes the set chain and shifts all these data. Its ideal calculation uses
`Ideal.span_singleton_mul_span_singleton` and `Fin.prod_univ_succ`, preserving
the exact Euler product (up to legal commutativity in `ℤ[G]`), and no
ring-element division or cancellation.

The zero-stage case is correct. The member theorem merely rewrites the first
ideal equality and extracts from `mem_mul_span_singleton`; it does not assume
that a terminal Fitting member is already given. What remains unproved is
presentation construction, dyadic-minus transport, identification with the
one-real covariant cone, full-dual Fitting membership, and a unit endpoint.
