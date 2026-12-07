# Verification of the full scalar CSR certificate

## Accepted statement and mathematical scope

For every `i : Fin 149155`, `133640 ≤ i.val` implies
`ordinaryPi (FullData.A.row i) = 0`. This is exactly the complete family of
15,515 scalar `b=0` CSR relations, not a first-third bound, external numerical
claim, or predicate on a renamed field abstraction. It proves only those rows,
not ordinary generation or any exact integral kernel relation.

The aggregate dispatch has 156 interval producers (155 binary branch tests).
The last interval fills the previously omitted 148640–148645 leaves from genuine
`ScalarShards/G150` proofs. Independently, rows 133640–133644 and 134447 come from
actual decompositions at 2,3,5,17,19 and 48463. The last of these simultaneously
belongs to a split-fibre block; this is a harmless duplicate proof, not an extra
row or altered count.

## Fresh coordinator reproduction

The complete closure was copied into `.scratch/elkies28-smxcoxm23-m4-total-review/member`.
No member-produced olean was used for the output artifact of the final target itself.
The base 14 pinned libraries come from
`.scratch/dk-sw-layer-36/source` with Lean 4.36.0 commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; no `/opt` Lean or Mathlib is used.
All computations were serialized with `-j1` and fd 9 on the shared compile lock,
each with a private `-o` output.

* Genuine prerequisite shard `ScalarShards/G150` compiled with raw exit 0.
* Repaired last group `ScalarGroups/G15` compiled in 2026-12-07T10:31:05–10:31:17Z,
  with reports `I150` through `I155` all in `propext`, `Classical.choice`, and
  `Quot.sound`.
* A function `Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows` source
  SHA-256 `33ec0b5c747c9ed273ee45a4a28dcdbacc4c3432901e61e17efd7e8e0a7b1fc5`,
  plus an independent final aggregate elaboration at
  `2026-12-07T10:43:32–10:43:37Z`. Its raw `#print sig` states precisely the
  above formula, and its raw axiom list is exactly the same three. See
  `logs/K28ScalarAllIntervals.{log,status}` and `replay-run-final.log`.
* Additional representative proofs `ScalarShards/G000` and `G156`, plus the
  `K28Scalar{CSR,Index,RawLookup,Fibre}` engines, were independently re-elaborated
  with standard axioms. Two final inspectors printed their row signatures and
  standard-three axiom reports.

Sixteen old group objects `out/ScalarGroups/G00`–`G14` (15 objects) were explicitly
adopted. Their hashes passed against the original member manifest, rather than
relabelling them as new coordinator compilation; `G15` and `K28ScalarAllIntervals`
were freshly rebuilt. `deps/adopted/ScalarShards` retains fresh representative
G000/G150/G156 logs, statuses, and objects (G150 is the omitted-six prerequisite).
`results/GROUP_MODULE_SOURCES.sha256` contains 16 source receipts; `SOURCE.sha256`
validates the collected source files.

## Independently checked special rows and non-scalar primitives

A separate copied-source replay in `.scratch/elkies28-special-rows-review`
successfully elaborated 15 modules (raw RC 0): sparse CSR conversion, actual
zero-extension, raw/scaled valuation corrections, a local norm multiplicity
lemma, a Kummer residual-prime exclusion, and the scripts for all six exceptional
rows. `review_special/review/receipts-all.tsv` contains all records.
The required raw declarations all have permitted-three axiom sets; examples
include `ordinaryPi_A_row_133640` through `ordinaryPi_A_row_133644`, and
`ordinaryPi_A_row_134447`. `review_special/review/accepted-declarations.json`,
`independent-audit.txt`, and `Receipt.sha256` were checked with `sha256sum -c`.
Only the pipeline/driver errors were repaired; mathematical source text was not
edited. These are alternative proofs to m4's repaired total, not extra rows.

## What is deliberately not proved

* No non-scalar `i < 133640` row relation is stated or generated here.
* Nothing implies `ordinaryPi` surjective, actual small-class generation,
  class cardinality/integral saturation, or literal exactness of the full
  relation submodule.
* No additional RH/GRH/ERH/hH/hgen/hrows premise, named external axiom, class
  number, global S>D fact, or rank claim is admitted in the imports or result.
  The scalar-family F2 structure is also not confused with all odd-primary data.
* The primitive raw/scaled valuation machinery does not produce all 133640
  non-scalar CSR factorizations. The earlier abandoned direction remains open
  until certificate generation supports those rows.

Thus this closes the scalar-relation gap, an important but proper subcomponent
of the usual `g_S=13`, ordinary generation, and final rank=28 chain. The latter
still return `NOT YET` in the ledger gate.
