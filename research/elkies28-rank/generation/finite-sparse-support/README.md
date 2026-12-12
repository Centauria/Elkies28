# Finite decoded support for localized sparse relations

`proof/K28LocalizedFiniteSparseSupport.lean` is a genuine Lean extension of
`proof/K28LocalizedSparseRow.lean`.

A nonzero CSR coefficient has an entry in the explicit decoded list, using
`PackedCSR.lookup_eq_zero_of_notMem`. The theorem
`smallRawCoordinate_of_finite_support` partitions those entries, not all 92945
raw indices. Each entry is either a selected `FullData.keep (retained j)` raw
coordinate or an explicitly listed bad raw coordinate. Bad coordinates carry

- a genuine rational prime;
- an equality of that prime with `below (rawPrime (bad j))`; and
- membership in the real nine-small-prime disjunction.

`Amod_mulVec_characterEvaluation_of_finite_bad_support` retains the exact ideal
norm, datum/selected-prime equalities, finite selected-prime injectivity,
membership, nondivisibility, norm-factor cover, decoded row and signed integer
principal-valuation inputs. It proves a genuine localized modular row relation
for every character. It neither asserts an ordinary integer matrix relation
nor assumes global raw-prime injectivity or class generation. A coefficient
being deleted from retained storage is not a vanishing proof.

## Verification

The lead directly replayed the complete file with `-j1` and explicit `.olean`
and `.ilean` outputs. `lead-replay-result.txt` records
`FINITE_SUPPORT_RC=0`. `lead-replay.stdout.log` prints all three signatures and
passes all three `assert_axioms_only` declarations using exactly
`[propext, Classical.choice, Quot.sound]`.

An early source-only repair corrected the direction of a `Set.range` witness
and qualified `K28TwoLocal.Amod`. No arithmetic statement was weakened to fix
compilation. The original error messages included a failed assertion with
error-generated `sorryAx`; only the current successful log is a passed audit.

This module supplies no concrete arithmetic row certificates by itself and does
not solve the original rank theorem. The two-row data discovery is a separate
pilot; each whole-row application still needs its own proof and axiom check.
