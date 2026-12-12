# Audit of the two concrete certified-row indices

`proof/K28PilotCertifiedRowIndices.lean` compiles with the actual result
`PILOT_INDICES_RC=0` in `lead-replay-result.txt`. Its five `assert_axioms_only`
checks in `lead-replay.stdout.log` use only `[propext, Quot.sound]`.

The substantive statements are `certifiedRow 11730 = 0` and
`certifiedRow 57766 = 1`, in the actual `Fin 92618` selected-row family and
`Fin 149155` source-row family. It follows that these two particular selections
are non-scalar and distinct. There is no prefix or all-rows source claim.

The initial large-numeral elaboration failure for `Fin (p+d)`/`Fin rows` was
repaired by stating the concrete dimensions explicitly. A later auxiliary
inequality tactic failure is resolved by applying `Fin.val` and natural-number
arithmetic. Neither changes the two literal row-index equations.

`proof/K28PilotLocalizedRows.lean` then proves the real mod-two equations at
these two positions, using the independently verified original row certificates.
Its checked result is `PILOT_LOCALIZED_ROWS_RC=0` in
`localized-link-result.txt`; its three strict assertions use only the standard
three axioms. This is a complete two-example integration, not full certified
localized relations or ordinary modulo-square generation.
