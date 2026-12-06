# Two-fibre boundary (Lean 4.36)

`K28TwoFibreExhaustion.current.log` records the actual height-one fibre above 2:
`simpleTwo` and `secondTwo`, with `secondTwo` obtained from the existing
`K28PrimeTwo.exists_prime_two_theta_add_one`, not from an assumed presentation.

`K28SimpleTwoProduct.resume.log` verifies the two actual Kummer witnesses at the
simple prime. `K28TwoLocalSquares.current.log` supplies the explicit adapter from
a square of each actual integral witness at `secondTwo` to `squareOnFibre χ 2`.
Its final theorems retain the second-prime `IsSquare` as a displayed implication.

`K28RamifiedTwoCore.log` independently checks the real second prime's
`intValuation_two_ramified : ramifiedTwo.intValuation 2 = exp (-2)` and
`intValuation_delta_ramified : ramifiedTwo.intValuation deltaO = exp (-1)`.
`K28RamifiedTwoBridge.log` identifies `RamifiedTwoRepair.ramifiedTwo` with
`K28KummerTwo.secondTwo`. The source of these checks is now in `src`.

The remaining numerical second-prime square is not proved here. In particular,
these files are not an unrestricted `squareOnFibre χ 2`, nor a proof of
`finrank W = 2`. The retained successful logs contain no `error:`, `sorryAx`, or
`native_decide`; the printed axioms of all checked declarations are exactly
`propext`, `Classical.choice`, and `Quot.sound`.

These are local checks that accompany the retained source. A later source-graph
replay will certify the final character construction using the actual remaining
small-prime witnesses.
