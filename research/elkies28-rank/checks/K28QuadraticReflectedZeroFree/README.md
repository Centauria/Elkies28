# K28QuadraticReflectedZeroFree: accepted bounded component

Functional-equation reflection proves `0<Re(s)<1/32` nonvanishing, critical-zero bounds and actual quadratic K28 Artin/ray consequences. It does not prove `hH`, the unresolved `1/2<Re(s)≤31/32`, GRH or generation.

No global class generation, complete ordinary presentation, `g_S0=15`, `g_S≤13`,
remotely owned `dim W=2`, or final rank 28 is claimed.

## Replay

`bash replay.sh` uses Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
the exact 14-entry pinned `LEAN_PATH`, private outputs and `-j1` under
`flock 9`. It refuses stale status; use a new `REPLAY_OUT` for another run.
`SOURCE.sha256` guards the accepted source bytes. Only K28QuadraticReflectedZeroFree are freshly
recompiled; the named adopted caches are dependencies, not a whole-upstream
rebuild in this batch.

Independent-copy replay status: K28QuadraticReflectedZeroFree rc=0 (5s). All 6 parsed `#print axioms`
reports contain only `propext`, `Classical.choice`, `Quot.sound`.
Raw signatures/logs, real timestamps and environment records are in
`verification/`; the original scoped report is `MEMBER_SCOPE.md`.
