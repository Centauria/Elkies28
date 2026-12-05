# K28BDFPrimePower: accepted bounded component

An actual quadratic K28 obstruction produces the genuine modulus-one nonprincipal ray character and equality of all twisted/untwisted BDF prime-power terms below 200440, including multiplicity and factor 2/tent/sqrt weights. The Weil/critical-line zero sum and positive full `S>D` remain missing. The 12 reports consist of the six theorem reports and their six Audit repeats.

No global class generation, complete ordinary presentation, `g_S0=15`, `g_S≤13`,
remotely owned `dim W=2`, or final rank 28 is claimed.

## Replay

`bash replay.sh` uses Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
the exact 14-entry pinned `LEAN_PATH`, private outputs and `-j1` under
`flock 9`. It refuses stale status; use a new `REPLAY_OUT` for another run.
`SOURCE.sha256` guards the accepted source bytes. Only K28BDFPrimePower Audit are freshly
recompiled; the named adopted caches are dependencies, not a whole-upstream
rebuild in this batch.

Independent-copy replay status: K28BDFPrimePower rc=0 (3s), Audit rc=0 (2s). All 12 parsed `#print axioms`
reports contain only `propext`, `Classical.choice`, `Quot.sound`.
Raw signatures/logs, real timestamps and environment records are in
`verification/`; the original scoped report is `MEMBER_SCOPE.md`.
