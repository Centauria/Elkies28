# Exactly thirty-one finite positions

`proof/K28PilotThirtyOneRows.lean` adds certified positions
`83459, 83460, 83461, 83462` to the earlier 27. It uses `Fin.append` and
`Fin.addCases` to select verified source relations, not a claim over arbitrary
other positions.  Its two standard-three-axiom assertions passed in the
registered build together with `K28ResidualRowBatchSix`; return code 0,
elapsed 180302.334 ms.

The set contains 30 explicitly proved non-scalar examples and one scalar-tail
case. Source 138691 is the scalar case, supplied by the previously verified
scalar interval theorem. No new all-row relation, positive class generation,
zero evaluation kernel, or original rank statement follows merely from the
number 31.

This is the checkpoint ending the incremental local-row pilot. Subsequent
integration first verifies the independently supplied complete non-scalar
ordinary-relation aggregate and its import, rather than silently claiming that
all rows are compiled. Any retained `.txt` receipts are local diagnostics and
are excluded from this checkpoint commit.
