# Residual row batch two: compiled-and-audited

Scope: four nonscalar local-relation components only, not the open exact-rank or generation theorem.
The external `worker-b/discovery.json` records are discovery/replay data only, not imported Lean proofs.

| attempt | elapsed seconds | return code | timed out | source hash matches current | OLean hash |
|---:|---:|---:|:---:|:---:|---|
| 1 | 316.322 | 0 | false | true | `04e22f8a4b58ab35c7b942ba756bbf79fe5190faa67d576ab0d3c19f97698989` |

All four algebraic norms were independently replayed with sign +1.
For each row, both direct and transported relations use exactly
`[propext, Classical.choice, Quot.sound]`; each literal certifiedRow bridge uses exactly
`[propext, Quot.sound]`.  These sets were checked against both the compiler's
`assert_axioms_only` and `#print axioms` output, not inferred from source text.

Whole-file attempts used: 1 of at most 2; each limit 720 seconds.
Deterministic replay RC: `0` (limit 120 seconds; timeout: `false`).
Source SHA-256: `877f1607ce9ee00171457c9308605faf1265753a2dc41537c0190bbe6b169c23`.

OLean SHA-256: `04e22f8a4b58ab35c7b942ba756bbf79fe5190faa67d576ab0d3c19f97698989`.
ILean SHA-256: `c6a1fc9c6e50f3e74d8ab242b944d9ec9dcef2b33b99abba01558fa3704b6c74`.

Deterministic input replay: `python -B research/elkies28-rank/generation/residual-row-batch-two/generate.py --check`.

Compiler: `lake env lean -j1 -o research/elkies28-rank/generation/residual-row-batch-two/K28ResidualRowBatchTwo.olean -i research/elkies28-rank/generation/residual-row-batch-two/K28ResidualRowBatchTwo.ilean proof/K28ResidualRowBatchTwo.lean`.

See `report.json`, `attempt1.result.json`, and `replay.result.json` for exact paths,
return codes, input/artifact hashes, timing, and the twelve theorem-level audit records.
