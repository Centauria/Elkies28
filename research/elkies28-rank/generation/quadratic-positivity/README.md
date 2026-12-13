# Positivity of an ordinary Kummer radical

`proof/K28QuadraticPositivity.lean` proves two genuine statements:

* `K28Backward.isTotallyPositive_of_forall_complexConj_eq_zero` proves that a
  unit-valued Kummer character which kills every complex conjugation has a
  totally positive radicand.
* `K28Backward.isTotallyPositive_of_classCharacter` then applies the validated
  ordinary class-character Kummer identity and the validated ordinary
  real-place vanishing theorem to any radical from the prescribed fixed field.

The construction extends each real embedding to the common algebraic closure,
constructs an associated complex conjugation, and uses that the Kummer radical
is fixed so that its real embedding is a square. It does not assume total
positivity, a narrow-class correction, nontriviality of the class character,
ordinary generation, or a unit basis.

## Independent validation

The production source hash is
`1453AB7FD9C06DCB6D357A43595494741DEFAE483C031716998FC61703D3F73F`.
The lead independently registered and ran
`lake build K28QuadraticPositivity:leanArts`, returning zero in 90342 ms.
The complete build consists primarily of cached dependency replay and ends
`Build completed successfully (29587 jobs)`. Both new theorems print their true
signatures and strict `assert_axioms_only` results using exactly
`propext`, `Classical.choice`, and `Quot.sound`.
The local build transcript is `lead-registered.stdout.log`.

The producer's second targeted attempt also returned zero. Its first attempt
used an incomplete import relationship, which was corrected in the second
attempt; only the second attempt and lead replay are evidence for the completed
source.

## Mathematical boundary

This does **not** prove that the radical is an S-unit, that all its valuations
away from a specified finite set are even, or that its correction half-ideal is
principal. Those statements require additional arithmetic, and the last one is
false in general. This component supplies neither ordinary modulo-square
generation, a dimension upper bound, nor the original rank=28 endpoint. The
objective remains to establish odd-place support while retaining the genuine
ideal-class correction, and then attack the remaining generation obstruction.
