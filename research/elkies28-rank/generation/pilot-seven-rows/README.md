# Seven explicitly verified localized source-row positions

`proof/K28PilotSevenRows.lean` is a finite wrapper for the following proved
source-row equations on the genuine localized `Character`:

| certified position | actual source row |
|---:|---:|
| 11730 | 0 |
| 57766 | 1 |
| 4720 | 2 |
| 83418 | 34672 |
| 83436 | 109300 |
| 83419 | 31408 |
| 83421 | 89675 |

All seven underlying source proofs were read and independently replayed by the
lead. This wrapper adds no arithmetic input beyond their exact equalities. It
is not a proof of the complete certified non-scalar family, ordinary modulo-square
surjectivity, or a zero localized evaluation kernel.

## Direct replay

The first attempted source-index rewriting failed at seven finite index bounds:
`pilotSevenPositions` left the index with a reducible `Fin 92618` annotation,
whereas `certifiedRow` expects definitionally equal `Fin (p+d)` input. Its
ordinary `rw` motive was not type-correct. This failure is preserved in
`attempt1.stdout.log`. The seven cases were made explicit with
`change (certifiedRow (literal : Fin 92618)).val < 133640` before applying their
proved index identities. No underlying row theorem was changed.

The corrected whole-file replay returned **RC 0**, with source SHA-256
`2005dd0c5e2a14ce73e4f3874189950db87de0cb256276048f2d10bc8dd8716e`.
`lead-replay.stdout.log` prints three exact signatures and three strict axiom
assertions, all using precisely `propext`, `Classical.choice`, `Quot.sound`.
`lead-replay-result.txt` records the process result and current source hash.

## Registered build

A genuine `lake build K28PilotSevenRows:leanArts
K28ResidualRow89675:leanArts` returned **RC 0** in **32193 ms**. See
`registered-build.result.txt`. The large dependency transcript is not committed.
The semantic result is exactly seven selected positions, not a family relation.
