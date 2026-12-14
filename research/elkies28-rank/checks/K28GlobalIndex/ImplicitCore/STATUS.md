# K28 implicit unit-core exploration

## Status

This is an external exploratory note, not a Lean theorem and not a
kernel-checkable global-index certificate.  The generic Lean interfaces in
`proof/K28PresentedIntegerCard.lean`, `proof/K28SelectedMinorCard.lean`, and
`proof/K28AB*` remain the only kernel-checked A6/A7 statements.

## Inputs

- `actual.sparse`: 149,155 x 92,638, 2,848,019 nonzeros, SHA256
  `64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45`.
- `selected.sparse`: 92,638 x 92,638, 1,662,030 nonzeros, SHA256
  `5C3684977F8E68AAD7BF9BC64805972B55BBD53A66DFADA95167266990FADD9B`.
  `SelectRows.py actual.sparse out v2minor.ids --replay` reproduced this
  hash exactly.
- `v2minor-inact.ops`: header `K28INACTOPS1 92638 92638`, 82,684 `p`
  pivots, 9,954 `s` hides, 477,735 `+` row additions, 8,898,971 bytes,
  SHA256
  `08AB4F5C76620AE1E81B98D8183589CB4FEFC785E39DAD15F55E63812D36E56D`.
- For comparison, the older `v2minor.pivots` has 76,892 unit pivots and
  1,418,963 row additions and leaves a 15,746-square core with 11,987,260
  nonzeros.

## Semantics found

`SparseUnitReduce.cpp --inactivate 1` removes hidden columns from the active
rows (`hide` deletes the column entries and records `s`); it does not write a
full matrix cofactor.  However, the recorded `+` row additions remain valid
unimodular row operations on the full selected matrix.  Ignoring the `s`
lines while retaining those columns/rows in the calculation is expected to
produce a 9,954-square residual core on the hidden columns.

A 5 x 5 toy matrix in `.scratch/k28-inact-replay-test-01` validated this
semantics: pivots=3, hides=2, adds=8, and manual full-matrix replay produced
residual block `[[12,-2],[-12,0]]` on rows `[1,3]` and columns `[2,4]`.

This is an external reduction only.  It is not verified in Lean, and a
unimodular row combination is not an original selected-row minor; the
hypotheses of `K28SelectedMinorCard` cannot be applied directly to the
9,954-square core.

## Numeric exploration

- `ImplicitCoreProbe.py`: 9,954 columns, 9,504 residual rows, 477,735 row
  additions; conditional full-rank index-bound bits 3,668,819, odd-bound
  bits 3,668,799, largest row-norm-bound bits 408.  Sampled hidden columns
  have `max_abs_bits` 70-73, median 64-66, and 9,941-9,950 nonzero residual
  rows.  The residual core is near-dense with roughly 70-bit entries.
- `.scratch/k28-inact-dense-01/replay_inact_core.cpp` was compiled with
  clang++ and replayed the full selected matrix plus tape.  It hit signed-64
  overflow at row addition 446,541 of 477,735 (e.g.
  `value -4564955021864020235 factor 1 src 5073478522214723200`), exit 3,
  peak 7,402,377,216 bytes, 10.719 s.  A wider-integer or sparse-bigint
  replay is needed to complete this experiment.
- `.scratch/k28-inact-i128-01/replay_i128.cpp` replayed the same tape with
  128-bit entries.  It completed in 11.309 s with peak 14,793,797,632 bytes,
  recording `pivots=82684 hides=9954 adds=477735 hidden_cols=9954
  residual_rows=9954`.  The residual 9,954 x 9,954 hidden block has
  98,953,980 nonzeros, 25,054 entries equal to ±1, 49,473,255 even entries,
  no all-even row, minimum row nnz 2, maximum row nnz 9,954, average row
  nnz 9,941.13, and maximum absolute bit length 81.  It is nearly dense;
  no further elimination has been run.
- The earlier external `K28CRT` reports use the same 9,954 x 9,954 literal
  core (`ExactBlockedDet.cpp:literal_minor`, `FLINT_REPLAY.md`): core bytes
  `396,328,488 = 24 + 4*9954^2`, rank 9,954, 1,381 20-bit odd primes.  The
  campaign reports 1,381 modular receipts verified but marks
  `replayed=0`, `second_replayed=0`, and Lean integration NOT YET.  The
  native strict-bound route (`K28TightBound`) verifies a bound on the older
  15,746 core only externally and supersedes the CRT route for the external
  index.  Neither route is a Lean proof.

## Next steps

1. The int128 replay of the implicit core is complete; coefficient growth and
   pivot/seed ordering are recorded above.  A sparse-bigint replay would only
   be needed if further elimination of the dense 9,954-square block is tried.
2. Only if the resulting certificate size is manageable, design a compact
   Lean checker; do not start a monolithic 840 MB `Metadata.lean` build.
3. Keep the existing verified bridges and avoid claiming A6 from these
   external numbers.
