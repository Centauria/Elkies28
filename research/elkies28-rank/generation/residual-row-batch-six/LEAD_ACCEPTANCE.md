# Lead acceptance: residual batch six

Production source: `proof/K28ResidualRowBatchSix.lean`.
SHA-256: `42B83F5D8010DA210C9EF6B06D3988CADF745115A8332F233C0FC2607A484B37`.

The lead replayed the entire file with `lake env lean -j1` and directed the
OLEan/ILean into the project build library. Return code 0; elapsed
197121.2632 ms. Twelve direct, literal-index, and transported assertions passed
with only standard axioms. The source defines non-scalar relations at 47998,
32431, 70985 and a genuine scalar-tail relation at 138691. The scalar case uses
`ordinaryPi_A_allScalarRows`, not a fabricated non-scalar denominator
certificate.

The combined registered `lake build` with `K28PilotThirtyOneRows:leanArts`
returned 0 in 180302.334 ms. All twelve batch assertions and both wrapper
assertions again used only the permitted standard axioms. These are four
additional exact positions: 83459, 83460, 83461, 83462. They complete the
local row-batch checkpoint, not the entire selected family, ordinary
modulo-square generation, or the original rank theorem.

Large dependency transcripts, intermediate `.txt` receipts, binaries, and
unreviewed generation scripts are not part of this checkpoint. The concise
proof documents and local verification logs remain available in the worktree.
No replay `.txt` was committed (see the user's file-submission requirement).
