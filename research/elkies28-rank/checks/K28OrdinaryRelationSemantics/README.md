# K28OrdinaryRelationSemantics: accepted bounded component

Six genuine K28 primes in raw order `[v32,v0,v9,v22,v42,v58]` and two literal raw rows produce actual class relations, independence and the induced quotient map. The raw 41 roots map `r17→r32`, `r19→r0`, `r21→r9`. Surjectivity, reverse kernel inclusion and the complete 92638-column presentation are absent. `RawRowAudit.txt` is supporting input, not a Lean proof.

No global class generation, complete ordinary presentation, `g_S0=15`, `g_S≤13`,
remotely owned `dim W=2`, or final rank 28 is claimed.

## Replay

`bash replay.sh` uses Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
the exact 14-entry pinned `LEAN_PATH`, private outputs and `-j1` under
`flock 9`. It refuses stale status; use a new `REPLAY_OUT` for another run.
`SOURCE.sha256` guards the accepted source bytes. Only K28OrdinaryRelationSemantics are freshly
recompiled; the named adopted caches are dependencies, not a whole-upstream
rebuild in this batch.

Independent-copy replay status: K28OrdinaryRelationSemantics rc=0 (3s). All 16 parsed `#print axioms`
reports contain only `propext`, `Classical.choice`, `Quot.sound`.
Raw signatures/logs, real timestamps and environment records are in
`verification/`; the original scoped report is `MEMBER_SCOPE.md`.
