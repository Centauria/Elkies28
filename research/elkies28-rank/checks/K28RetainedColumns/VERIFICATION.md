# Verification record

## Final fresh run

- Component: retained original indexing and exact signed zero-column deletion.
- HEAD: `6722cdc` on `local/elkies28-arithmetic`; current HEAD includes `e354332`.
- Lean: 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, invoked by
  `elan run leanprover/lean4:v4.36.0`.
- Pinned layer: `.scratch/dk-sw-layer-36/source`, exactly 14 `LEAN_PATH` entries;
  no `/opt` Lean/Mathlib substitution.
- Compilation: serial `-j1`, unique private `.olean.tmp-*` outputs renamed only
  after raw RC 0, external `flock 9` on the prescribed compile lock.
- Fresh module statuses: 164, all raw compiler RC 0. Every one of the 156 row
  groups was freshly elaborated; no accepted new-component cache was substituted.
- Original `#print axioms`: 187 reports, all subsets of
  `{propext, Classical.choice, Quot.sound}`. `sorryAx` is absent.
- A declaration-anchored source scan rejects `axiom`, `opaque`, `unsafe`, `sorry`,
  `admit`, `native_decide`, `External.*`, and `implemented_by` in new Lean code.
  Documentation occurrences are not used as declarations.

`verification/run1/environment.txt` records the real start timestamp, exact
HEAD/branch, compiler version and expanded pinned path. `status.tsv` has raw RC,
wall time, UTC start/finish and source SHA-256 for every module.
`finished.txt` records the successful finalization timestamp.

## Mathematical checks reviewed

1. A nonzero packed lookup forces the original column to occur in the decoded
   row. The all-entry scan makes that column admitted; the accepted, separately
   checked round-trip scan constructs its retained inverse. This proves the
   backward signed-integer range implication rather than inferring it from F2.
2. Conversely, accepted `FullData.keep_exact` supplies an odd entry witness for
   each retained column; nonzero cast mod 2 implies nonzero signed entry.
3. The 92637 adjacent checks prove `StrictMono FullData.keep`, hence the ordered
   original-range equivalence.
4. At each of the 307 dropped indices, the kernel checks its bound, inverse and
   exclusion from retained admission. At every excluded original index, a second
   global scan recovers the dropped index. These are equivalences, not list
   assertions. The zero-subtype cardinality follows by `Fintype.card_congr` from
   `droppedZeroEquiv`, avoiding large subtraction/cardinality evaluation.
5. Pointwise case split on original range membership proves that each actual raw
   row equals its retained row zero-extended at exactly those dropped columns.

No numerical/Python/GP statement is used as a Lean proof. The Python audit
authenticates payload hashes and regenerates bounded checks; Lean checks the
Boolean computations against the accepted packed signed payload.

## Limits

All ordinary prime/class construction, principal-relation semantics, mod-square
class generation, integral-kernel exactness, class number and final rank remain
outside this component. No attempt was made to verify those targets here.

## Post-run manifest audit

The first aggregate manifest command used `rg --files` beneath the globally
ignored `.ultramath/` directory and therefore listed only `replay.sh`. This did
not make any proof cache stale: every one of the 164 raw status records contains
its actual source SHA-256, and the independent consistency check recomputed and
matched all 164 source hashes and private outputs. The complete aggregate
manifest was then regenerated with `rg --files --no-ignore`; `replay.sh` was
corrected to use the same flag for future runs. Only the packaging script changed
at that step, not any elaborated Lean source. `SOURCE.sha256` and
`verification/run1/new-sources.complete.sha256` are the complete corrected
manifest; the original one-line run artifact is left unrevised for transparency.
