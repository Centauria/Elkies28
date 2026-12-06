# K28: complete local squares above 48463

This directory records a finite arithmetic component, not a claim that `dim W = 2`.

## Proved results

- `src/K28All48463Certificate.lean` identifies the two actual maximal-order primes over 48463: `Prime48463Root5956.w` and `Prime48463Root36551.v`. Their ramification indices differ, they are distinct, and `primesOver_eq_pair` proves fibre exhaustion.
- `Elkies28.K28Small48463.All48463.chi110Unit_small48463_isSquare` and `chi101Unit_small48463_isSquare` prove actual local squares at every prime over 48463. The ramified branch uses an explicit integer uniformizer, Hensel congruences, and the exact aggregate residue certificates; mere parity is not used as a square proof.
- `src/K28ActualSmallSquares48463.lean` transports the unit statements to the integral witnesses using `chi110Unit_value`, `chi101Unit_value`, and `NumberField.RingOfIntegers.coe_eq_algebraMap`. Its actual conclusions are
  `Elkies28.K28KummerCertificates.chi110_squareOnFibre_48463 : squareOnFibre chi110_integral 48463`, and the same result for `chi101`.

All corresponding axiom reports are exactly `{propext, Classical.choice, Quot.sound}`.

## Records

- `K28All48463Certificate.log`: full fibre characterization and both unit-local-square statements.
- `K28Ramified48463CertificateCore.log`, `K28Ramified48463Chi110.log`, `K28Ramified48463Chi101.log`: the explicit ramified-prime and Hensel evidence.
- `K28Small48463Certificate.log`: the simple-prime square evidence.
- `verify.log`: the successful source verification pipeline and source hash.
- `ActualSmallSquares48463.log`: the integral-witness fibre adapter and its axiom report.
- `LocalProductCertificate.log`, `OddAggregateSquare.log`: generic arithmetic/Hensel aggregation steps, separately typechecked in the target source directory. These are not substitutes for the actual numerical instances.

The aggregate source `src/K28All48463Certificate.lean` had SHA256
`F87F9CBF5F07D90F03ACF155EB2919EA32FEFB3D8DBADFCA1B582E8954F18877`.

The build used Lean 4.36.0 with the pinned dependency environment. The local adapter was checked against the successfully verified dependency cache; the separate complete source-graph replay is directed to `verification/small-squares-48463/`.

No hgen, hcover, hrel, hH, `dim W = 2`, or class-group generation theorem is assumed as a new premise. Results for small primes other than 48463 and the final localized-character and dimension conclusions remain outside this certificate's scope.
