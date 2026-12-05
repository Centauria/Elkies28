# K28SmallDyadicFibre: accepted bounded component

The two actual dyadic primes are distinguished by `theta` and `theta+1` and exhaust the fibre. An injective normalized-factor `Fin 2` family has range cardinal 2, actual `classGroupMk` transport and small-localized class killing. Only 2 of 17 small blocks are supplied; ordinary presentation/complement is still missing.

No global class generation, complete ordinary presentation, `g_S0=15`, `g_S≤13`,
remotely owned `dim W=2`, or final rank 28 is claimed.

## Replay

`bash replay.sh` uses Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
the exact 14-entry pinned `LEAN_PATH`, private outputs and `-j1` under
`flock 9`. It refuses stale status; use a new `REPLAY_OUT` for another run.
`SOURCE.sha256` guards the accepted source bytes. Only K28SmallDyadicFibre are freshly
recompiled; the named adopted caches are dependencies, not a whole-upstream
rebuild in this batch.

Independent-copy replay status: K28SmallDyadicFibre rc=0 (7s). All 7 parsed `#print axioms`
reports contain only `propext`, `Classical.choice`, `Quot.sound`.
Raw signatures/logs, real timestamps and environment records are in
`verification/`; the original scoped report is `MEMBER_SCOPE.md`.
