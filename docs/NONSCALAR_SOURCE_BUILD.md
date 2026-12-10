# Source-only non-scalar Batch build

`proof/NonScalar/GeneratedShards/` contains packed 100-row Batch modules and
one `BatchInterval.lean` per Batch. `proof/NonScalar/GeneratedAggregates/`
contains the balanced interval tree ending at
`NonScalar.GeneratedAggregates.R000000R133640`.

The source generator is `scripts/non-scalar/generate_source_dag.py`. It uses the
private, already prepared full source plan and `generate_shard_rows.render_row`,
writes the standalone Row files only below `.scratch`, and writes the packed
Batch/aggregate sources below `proof/`. It does not invoke Lean and does not
create proof receipts or use raw-input hash/metadata gates.

From the repository root, regenerate the complete source tree with:

```sh
python3 scripts/non-scalar/generate_source_dag.py --workers 16
```

The final source-only acceptance command is an ordinary clean Lake build of the
final aggregate module, using the locked Lean/Mathlib dependencies:

```sh
LAKE_NUM_THREADS=3 LEAN_NUM_THREADS=1 \
  lake --no-ansi build --fail-fast NonScalar.GeneratedAggregates.R000000R133640
```

The final module contains `#print axioms ordinaryPiOn_0_133640`. A successful
build and that report are the evidence for the formal statement; source
generation alone is not a proof. The statement is the exact non-scalar
`OrdinaryPiOn 0 133640` statement over `FullData.A.row`, not an assertion of
integer-kernel exactness, ordinary generation, or `rank_elkies28`.
