# Coordinator verification: K28BDFCoefficients

`smxbzai3k/m5` was accepted strictly as BDF's non-prime constants and ideal /
polynomial prime-coefficient semantics. `SOURCE.sha256`, all adopted
`DEPENDENCY_OLEANS.sha256` entries and the member receipts passed, including
the byte-identical canonical `TotalRealK28` source.

Five freshly copied/co-recalled modules compile with raw zero exits (the
independent run finished at `2026-12-06T17:43:42Z`) and 32 raw axiom reports
within `{propext, Classical.choice, Quot.sound}`. The joint Audit compiles.
The constant definitions, discriminant/signature real-place rewrites,
alternating-series and gamma bounds are checked directly. The inertia formula
keeps `f ∣ e`; the invalid `3 log p` shortcut was rejected rather than used to
erase higher-degree places. The verified Kummer--Dedekind finite-place
reindexing includes both injection and surjection, with degree retained.

NOT YET: complete splitting data, evaluation of all 18,300 terms, the strict
threshold `S(200440) > D(K28)`, generation and integral exactness. Approximate
external values are supporting numerics only and are not Lean axioms.

`bash replay.sh` reruns these five modules with the pinned environment but not
an upstream full-tree build. Use a fresh `REPLAY_OUT`.
