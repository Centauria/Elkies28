# Coordinator verification: K28OrdinaryRankBridge

Origin: accepted `smxb9nm13/m5`. `SOURCE.sha256` and all adopted
`DEPENDENCY_OLEANS.sha256` entries passed. The independent copied source at
`.scratch/elkies28-smxb9nm13-m5-review/` matched the checked bytes and compiled
with Lean 4.36.0, ending with 12 standard-only reports.

The proof review distinguishes the ordinary mod-two quotient map from any
unproven surjection. Every literal FullData.A row has the literal mod-two row as
its image. `finrank_range...≤20` follows when actual all-row kernel semantics
are supplied, through lower row rank ≤ ker finrank and rank-nullity of the direct
map. It is not a generation-free whole-group theorem; actual surjection and the
integer kernel equality are separately explicit premises where needed.

No full retained prime family, 149155 actual relations, class number, generation
or integer exactness is included. `SOURCE.sha256` fixes the reviewed component
and direct source dependencies, while `DEPENDENCY_OLEANS.sha256` pins the two
adopted compiled environments. `replay.sh` regenerates all new-source receipts
and a static verified `Receipt.sha256` only after a successful compilation and
axiom parse.
