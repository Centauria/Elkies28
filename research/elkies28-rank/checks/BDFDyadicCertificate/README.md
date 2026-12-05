# BDFDyadicCertificate: accepted bounded component

For actual `dyadicThetaPrime`, the full 17-term BDF sum at T=200440 is greater than `13/5`. This uses the true maximal-order norm-two prime and exact real/rational bounds, matching OnBach equation (14). The other 18,283 numerical summands, archimedean correction and full `S>D` are not proved.

No global class generation, complete ordinary presentation, `g_S0=15`, `g_S≤13`,
remotely owned `dim W=2`, or final rank 28 is claimed.

## Replay

`bash replay.sh` uses Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
the exact 14-entry pinned `LEAN_PATH`, private outputs and `-j1` under
`flock 9`. It refuses stale status; use a new `REPLAY_OUT` for another run.
`SOURCE.sha256` guards the accepted source bytes. Only K28BDFDyadicCertificate Audit are freshly
recompiled; the named adopted caches are dependencies, not a whole-upstream
rebuild in this batch.

Independent-copy replay status: K28BDFDyadicCertificate rc=0 (4s), Audit rc=0 (2s). All 29 parsed `#print axioms`
reports contain only `propext`, `Classical.choice`, `Quot.sound`.
Raw signatures/logs, real timestamps and environment records are in
`verification/`; the original scoped report is `MEMBER_SCOPE.md`.
