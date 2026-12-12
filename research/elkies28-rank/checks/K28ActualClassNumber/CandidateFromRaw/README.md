# CandidateFromRaw: literal-primary-row candidate producer

## Boundary and actual input

This component **produces a candidate corpus**; it does not verify a class group
or class number, and it does not read any prior `aggregate.gp`, `half.gp`,
candidate TSV, or sparse `J` during production. The only generation inputs are
an explicit prepared directory and a native GP executable, both named on the
command line.

The entry point is deliberately a **bounded start**. `PREPARED` must contain the
literal files `rows.gp`, `rowcsrs.gp`, `roots.gp`, and `specials.gp`. They export
the actual 20×149155 literal K28 weight matrix `W` (restricted to its 73924
actually used rows), the corresponding raw `[a,b,NN,dn]` rows, their raw CSR,
92928 ordinary `RootDatum` labels, and 17 special labels. Here `W` is the actual
literal K28 object, not a replacement weight matrix or an inferred unit matrix.
The old public preparation pipeline can create these files from the bundled raw
artifacts; this component neither re-runs that pipeline nor treats
`preparation.json` as an arithmetic certificate. It does not reproduce all Lean
source exports or every one of the 149155 arbitrary unused rows.

`ProduceCandidates.gp` contains no private absolute path. `replay.py`
instantiates its path/limit tokens solely from CLI arguments into a fresh
private directory. A prepared manifest is not consulted by the generator.

## Native computation

The GP 2.18.1 program requires exactly `version()=[2,18,1]`, sets
`factor_proven=1`, runs real maximal-order `nfcertify`, and uses the literal
isomorphism
`iso=-(x+3436517841995946837496929249)/64023127168000` with **no extra `/dn`**.
For every selected literal row, the field element is exactly
`z=d[2]+d[3]*iso`. The complete production does all 73924 rows, with row IDs in
the actual 149155-row namespace.

For each such row it checks:

- the exact full NF norm `nfeltnorm(K,z)==NN/dn`;
- all integer numerator primes together with all index-prime factors of `c1`;
- every maximal-order `idealprimedec` branch, including `f>=2`, with integral
  principal valuations and full residue-degree-weighted norm cover;
- the actual ordinary/special root-source label, exactly one source leaf per
  degree-one branch, and one-based `p*4+k` GP branch indices;
- the complete principal-ideal HNF and the original raw CSR valuations.

The fresh full vectors `G` are accumulated by scalar in-place component updates
from the fresh principal valuations, without passing a large Map as a function
argument or copying twenty large component Maps on each update. A key is born
from a computed nonzero principal valuation, not from an old candidate key.
Even a final zero vector therefore remains an actual computed output. At the
end the producer requires full-mode evenness and constructs a fresh `Half` map
with `G=2*Half`. No `T` table and no `G`-versus-old-candidate comparison exists
in the producer.

Candidate-key counts are kept distinct from all visited physical NP branches.
After the literal loop, `computed-zero-NP-branches.tsv` explicitly emits every
visited NP branch for which every selected row's actual principal valuation was
zero, with its residue degree (`F=2` included, never prefiltered). Those
zero-only physical branches are computed diagnostics, not fabricated additional
nonzero candidate records. Candidate vectors cancelled to zero are counted
separately. Both categories are possible only after the per-row all-branch norm
cover and full principal HNF checks have run. Literal subset runs are explicitly
not complete products and are not expected to be even.

## Commands

Use ordinary **CPython 3.12 stdlib** and an explicit **native PARI/GP 2.18.1**.
No `uv`, third-party Python package, shell wrapper or PowerShell wrapper is
required. Outputs and private receipts stay in the caller-designated directory;
none is a source-control deliverable. `PYTHONOPTIMIZE`/`-O` is rejected;
`CHECKPOINT 0 python_optimize_flags=0 native_workers=1` is displayed before a
run. Parents should replace the metavariables below with their own paths.

Small actual literal smoke:

```
python -B replay.py --prepared PREPARED --gp GP_2_18_1 --row-limit 4 --progress-every 1 --output-dir FRESH_PRIVATE_SMOKE
python -B replay.py --prepared PREPARED --gp GP_2_18_1 --row-limit 64 --progress-every 16 --output-dir ANOTHER_FRESH_PRIVATE_SMOKE
```

The smoke marker is `LITERAL_SUBSET_SCHEMA_SMOKE_COMPLETE`. A bounded prefix
can have odd totals; in that case no half table is emitted and the result cannot
be promoted to a complete candidate set.

Complete production:

```
python -B replay.py --prepared PREPARED --gp GP_2_18_1 --progress-every 1000 --output-dir FRESH_PRIVATE_FULL_PRODUCTION
```

`replay.py` creates only this fresh output tree, with native snapshot, raw
stdout/stderr, checkpoints, private receipts, and:

```
FRESH_PRIVATE_FULL_PRODUCTION/candidate-tables/aggregate.gp
FRESH_PRIVATE_FULL_PRODUCTION/candidate-tables/half.gp
```

Both are `[p,oneBasedGPindex,rawColumnOrMinusOne,[20 signed integers]]`, and
`half.gp` is computed directly from the newly generated full map. They are ready
as **candidate-table input** to the separate existing verifier. Production
requires 73924 completed literal rows and 73927 actually generated branch keys;
it does not force an output hash or copy an expected numerical table.

The native command actually used is recorded in the private receipt and is
formed solely from CLI paths:

```
GP_2_18_1 -s 512000000 --default parisizemax=1200000000 FRESH_PRIVATE_FULL_PRODUCTION/input-script.gp
```

There is no arithmetic timeout and only one newly launched GP worker. Output
never overwrites an existing file tree. Any native stderr, including a stack
warning, rejects the run. The known native `Goodbye!` stdout trailer is handled
explicitly; an old stdout file, a bare zero return code, or a partially printed
marker is not accepted. Disk tables are also streamed through exact
20-integer/full-twice-half checks before the wrapper reports success.

On Windows, the receipt's `direct_child_memory` records the native GP child's
`GetProcessMemoryInfo` working-set and private-pagefile peaks, including via its
retained handle after a normal exit. These are process peaks, not host-wide
maxima. An unavailable measurement is recorded as `null`, not as zero. The
producer's earlier completion receipt predates this addition; its missing peak
is not reconstructed. The separate full verifier's measured resource receipt
and the smoke test of this addition are distinguished in `RESULT.md`.

On full success the terminal native frame starts with
`CANDIDATE_FROM_LITERAL_PRIMARY_ROWS_COMPLETE` and reports literal rows,
computed branches, actual NP degree-one/other-degree counts, source-leaf
namespace/cardinality consistency, computed zero vectors, and the total/residue
degrees of physical NP branches whose literal principal valuations stayed zero.
The latter are listed separately in `computed-zero-NP-branches.tsv`; zero residue
`f=2` branches are output after computation, rather than pre-omitted. This marker means
**candidate generated from literal primary rows**, not "group verified".

## Separate acceptance replay and post-production diff

The independent verifier must be run afterward as a new native execution:

```
python -B ../RealTwoTorsionIdeals/replay.py --prepared PREPARED --candidate-tables FRESH_PRIVATE_FULL_PRODUCTION/candidate-tables --gp GP_2_18_1 --output-dir ANOTHER_FRESH_PRIVATE_REPLAY
```

Its `WEIGHTED_TABLE_REPLAY_COMPLETE` acceptance is separate from this producer's
terminal marker. Merely generating candidate files is not that acceptance.

Only after production, an optional explicit old-corpus comparison may be run:

```
python -B compare_existing.py --generated FRESH_PRIVATE_FULL_PRODUCTION/candidate-tables --existing OLD_CANDIDATE_TABLES --output-dir FRESH_PRIVATE_DIFF
```

Add `--old-j OLD_OR_INDEPENDENTLY_REPLAYED_SPARSE_J_DIRECTORY` to compare all
twenty sparse `J-00.tsv` ... `J-19.tsv` with the fresh half vectors. This helper
is not imported or called by production. Any key/vector/count difference is
reported as a difference, never replaced with an expected answer. All receipts,
comparison JSON and logs remain in caller-designated private directories; none
belongs in Git.

## NOT YET / explicit non-claims

This is only a replayable **candidate generator**. The corpus recorded in
`RESULT.md` has separately passed the existing verifier, was replayed by the
lead, and compared exactly with the earlier independently verified candidates.
Any future newly prepared input or newly generated candidate corpus requires a
fresh separate acceptance replay as well. The following remain unfinished
in this component and in the main class-number objective:

- ordinary-class injection and the exact ordinary class number; the available
  conditional Lean connector and external arithmetic must not be conflated;
- generic class-family/character **unit-cover connection**;
- an actual `NumberField.classNumber` computation, ordinary generation, or
  selector-class equality;
- unit saturation, a full regulator, and global index instantiation in Lean;
- the mathematical class-number/two-torsion-rank conclusions that depend on
  those separate arguments.
