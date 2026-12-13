# Residual row batch four: compiled-and-audited

Scope: four nonscalar local-relation components only, not the open exact-rank or generation theorem.
The bounded external `discovery.json`/`accepted.json` records are replay data only, not imported Lean proofs.
Literal slots 31 through 63 were inspected (32 new after the required row 31). Exactly the retained triples `(31,70298,83449)`, `(34,56179,83452)`, `(35,38939,83453)`, `(36,124919,83454)` are in this proof.

Bounded-discovery replay RC: `0`; artifacts unchanged: `true`.

| attempt | elapsed seconds | return code | timed out | source hash matches current | OLean hash |
|---:|---:|---:|:---:|:---:|---|
| 1 | 457.925 | 0 | false | true | `337d9f48fec300b809304b9bf0720df9ec290294098fe937babc416456763a0d` |

All four algebraic norms and signs were independently replayed: 70298: sign +1, 56179: sign +1, 38939: sign +1, 124919: sign -1.
For each row, both direct and transported relations use exactly
`[propext, Classical.choice, Quot.sound]`; each literal certifiedRow bridge uses exactly
`[propext, Quot.sound]`.  These sets were checked against both the compiler's
`assert_axioms_only` and `#print axioms` output, not inferred from source text.

Whole-file attempts used: 1 of at most 2; each limit 720 seconds.
Deterministic replay RC: `0` (limit 120 seconds; timeout: `false`).
Source SHA-256: `8765e92fc1bc72de95dcaf9c323f2d2a1b101da4cd48e0f4ce069e4015312058`.

OLean SHA-256: `337d9f48fec300b809304b9bf0720df9ec290294098fe937babc416456763a0d`.
ILean SHA-256: `8123109dcfef1b34cc976f9005edf5d5ddb46f594038915149b412e61b468a7a`.

Deterministic input replay: `python -B research/elkies28-rank/generation/residual-row-batch-four/generate.py --check`.

Compiler: `lake env lean -j1 -o research/elkies28-rank/generation/residual-row-batch-four/K28ResidualRowBatchFour.olean -i research/elkies28-rank/generation/residual-row-batch-four/K28ResidualRowBatchFour.ilean proof/K28ResidualRowBatchFour.lean`.

See `report.json`, `attempt1.result.json`, and `replay.result.json` for exact paths,
return codes, input/artifact hashes, timing, and the twelve theorem-level audit records.
