# Literal sparse-row certificate for 15,520 real KSW rows

**Status: fully re-created, kernel-checked rank lower bound 15,520 for the
actual selected CSR rows; not rank 92,618, GRH generation, a class-group
upper bound or `rank_elkies28`.**

## Mathematical content

`formal/SparseRowCert.lean` takes `data : List (Nat × List Nat)` where each row
stores a leading column and its sparse support.  It proves `data.length ≤
M.rank` if:

* leading positions are strictly increasing;
* every support entry is at least the declared leading position;
* each declared leading position belongs to its support;
* all leading positions lie in the matrix width;
* an explicit matrix row `ρ i` equals the support vector of `data.get i`.

Sorted leading positions imply injectivity.  Distinct-leading rows are linearly
independent in the existing `RankCert2` sense.  The implementation avoids the
member's abandoned quadratic Fin/get scans: support/membership conditions are
linear lists, unlike finite function enumeration over the full ambient width.

`formal/PayloadDataOnly.lean` contains exactly the 15,520 literal
`(lead,support)` rows.  It is 521,430 bytes, not an opaque input axiom.
`PayloadSortedOnly`, `PayloadMinLinear`, `PayloadOtherLinear` discharge those
decidable conditions with ordinary `decide`; `PayloadSparseFinal` gives

```
15520 ≤ M.rank
```

for any `M : Matrix (Fin m) (Fin 92638) (ZMod 2)` whose explicitly selected
rows are the given sparse rows.  This is a transport interface, not a single
149155-by-92638 Lean literal matrix or a proof of the full KSW rank.

The first independent Python/Lean/TSV/CSR replay verifies every selected row
against the literal KSW `RelationReduced.csr`, with hash
`d41a44d0126b8b49b4cd8affad9481678c4ce9086adb52f266b424bd523c94f2`.
It confirms all leads are distinct, the data is the complete set of 15,520
least columns, and the generated five Lean source files and TSV are
byte-identical to the recovered member artifacts.  `Verification.log`
records `Lean=TSV=CSR` and `coverage_all_distinct_leads=True`.

## Fresh serial Lean build and resource limits

All dependency modules were rebuilt from the independently regenerated source,
with no other large Lean imports running.  Every phase exited 0, has no
`sorryAx`/compile error, and every #print axiom is a subset of
`propext/Classical.choice/Quot.sound`; some arithmetic conditions need fewer.
The total job took about 167 seconds.

| phase | elapsed | maximum RSS (KiB) |
|---|---:|---:|
| data definition | 54.45 s | 9,596,204 |
| sorted leads | 16.78 s | 14,688,612 |
| minimum entries | 48.63 s | 14,822,472 |
| pivot/width bounds | 30.00 s | 14,914,248 |
| final theorem | 13.86 s | 6,962,940 |

Full resource receipts are the per-phase `.time` files, kept here.  The later
consumer import takes 2.59 s and about 6.95 GB maximum RSS.  This makes future
reuse practical but explains why a single full-elimination copy could not be
safe to add concurrently on this VM.  Do not report these as tiny runtime
bounds for a future 92,618-row certificate.

`PayloadConsumer.lean` imports the compiled chain, constructs a literal matrix
with precisely the selected rows, verifies its length 15,520, and applies the
final theorem to it.  A first consumer attempt reached the standard recursion
limit at the length `decide`; after increasing `maxRecDepth` to 1,000,000 in
that literal-length example, it compiles without errors.  The actual main
payload proof had already compiled and is not affected by this parameter
choice.  Concrete matrix and main/consumer printouts are standard as well.

## How this differs from prior partial certificates

The older literal format certified 128 preliminary rows.  The greedy
elimination work later showed that the old row-only route is capped by the
distinct-leading columns of this CSR.  This contribution actually saturates
that sparse-row cap at **15,520**, rather than merely measuring it or proposing
another format.  The previous separate `Transcript`/row-space certificates
remain useful for elimination results; this file uses only actual original
rows.

It still supplies only a lower bound 15,520 on matrix rank, not the 92,618
required for the full class-nullity estimate, nor principal-ideal generation
by small primes under quadratic Dedekind GRH.  It does not establish a class
group, Selmer, or Mordell–Weil bound.  It does not contradict the derivative
no-go for three actual independent ramified class images, because matrix
row-rank and class-image independence are different notions.

## Reproduction

The input TSV/JSON and deterministic Python producer/checker are preserved
here.  For the high-memory full replay, run serially from the project root
with the already built export path:

```
export LEAN_PATH=.scratch/sparse-payload-review:.scratch/descent-export:$LEAN_PATH
python3 gen_sparse_cert.py --csr research/elkies28-rank/checks/FullMatrix/data/RelationReduced.csr --out .scratch/sparse-payload-review/PayloadDataOnly.lean
python3 verify_sparse_cert.py --csr research/elkies28-rank/checks/FullMatrix/data/RelationReduced.csr --tsv .scratch/sparse-payload-review/PayloadSparseRows.tsv --data .scratch/sparse-payload-review/PayloadDataOnly.lean
```

Then compile `SparseRowCert` and each of `PayloadDataOnly`,
`PayloadSortedOnly`, `PayloadMinLinear`, `PayloadOtherLinear`,
`PayloadSparseFinal` in that order, serially with `-o` into the same
`.scratch/sparse-payload-review` directory.  Existing oleans were also copied
to `.scratch/descent-export` for lighter consumer checks.
