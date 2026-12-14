# Residual row batch five: compiled-and-audited

Scope: four nonscalar local-relation components only, not the open exact-rank or generation theorem.
The fresh `discovery.json`/`accepted.json` records are replay data only, not imported Lean proofs.
Literal residual slots 37 through 40 decode respectively to source rows 125816, 31132, 94637, 111209,
at certified positions 83455 through 83458.  These are actual packed values, not named-number claims.

| attempt | elapsed seconds | return code | timed out | source hash matches current | OLean hash |
|---:|---:|---:|:---:|:---:|---|
| 1 | 253.848 | 0 | false | true | `8774d434f0b127f6c88d7ad79c8cb40a6edcd23f4fae64012e6798c342455470` |

All four algebraic norms and signs were independently replayed: 125816: sign -1, 31132: sign +1, 94637: sign -1, 111209: sign -1.
For each row, direct and transported relations must use exactly
`[propext, Classical.choice, Quot.sound]`; each literal certifiedRow bridge exactly
`[propext, Quot.sound]`.  The report checks both compiler `assert_axioms_only` and
`#print axioms` output, never source-text inference or a bare process return code.

Whole-file attempts used: 1 of at most 2; each limit 720 seconds.
Generation replay RC: `0`.
Discovery replay RC: `0`.
Source SHA-256: `94989621df4ce15b43781e87ba9a28a023e524bae799819aa1a45fd9e41fd4f6`.

OLean SHA-256: `8774d434f0b127f6c88d7ad79c8cb40a6edcd23f4fae64012e6798c342455470`.
ILean SHA-256: `669058edbb1996c69b6ae403c4c601be05a5e8f5e37169c3bcb541d8ec15f4d6`.

Compiler: `lake env lean -j1 -o research/elkies28-rank/generation/residual-row-batch-five/K28ResidualRowBatchFive.olean -i research/elkies28-rank/generation/residual-row-batch-five/K28ResidualRowBatchFive.ilean proof/K28ResidualRowBatchFive.lean`.

See `report.json`, the attempt receipts/logs, and replay receipts for exact paths,
hashes, timing, resource preflight, and all twelve theorem-level audit records.
