# Residual row batch three: compiled-and-audited

Scope: four nonscalar local-relation components only, not the open exact-rank or generation theorem.
The external `worker-b/discovery.json` records are discovery/replay data only, not imported Lean proofs.

| attempt | elapsed seconds | return code | timed out | source hash matches current | OLean hash |
|---:|---:|---:|:---:|:---:|---|
| 1 | 419.821 | 0 | false | true | `7458fb82aa86520273e0ac3e7e3ddcbfe6619023672080312eeced7af2ed5334` |

All four algebraic norms and signs were independently replayed: 84352: sign +1, 105124: sign -1, 99399: sign +1, 32615: sign -1.
For each row, both direct and transported relations use exactly
`[propext, Classical.choice, Quot.sound]`; each literal certifiedRow bridge uses exactly
`[propext, Quot.sound]`.  These sets were checked against both the compiler's
`assert_axioms_only` and `#print axioms` output, not inferred from source text.

Whole-file attempts used: 1 of at most 2; each limit 720 seconds.
Deterministic replay RC: `0` (limit 120 seconds; timeout: `false`).
Source SHA-256: `c96379a4e87729d9a879e650465a7f46993ca4fe459b1993bf75dc46f1384e73`.

OLean SHA-256: `7458fb82aa86520273e0ac3e7e3ddcbfe6619023672080312eeced7af2ed5334`.
ILean SHA-256: `ef76ba14c904ebe02322ff7cf9b5bee6a931591de00ba99f05322e1dd0197df5`.

Deterministic input replay: `python -B research/elkies28-rank/generation/residual-row-batch-three/generate.py --check`.

Compiler: `lake env lean -j1 -o research/elkies28-rank/generation/residual-row-batch-three/K28ResidualRowBatchThree.olean -i research/elkies28-rank/generation/residual-row-batch-three/K28ResidualRowBatchThree.ilean proof/K28ResidualRowBatchThree.lean`.

See `report.json`, `attempt1.result.json`, and `replay.result.json` for exact paths,
return codes, input/artifact hashes, timing, and the twelve theorem-level audit records.
