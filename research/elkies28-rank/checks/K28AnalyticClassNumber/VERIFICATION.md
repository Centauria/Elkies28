# Coordinator verification: K28AnalyticClassNumber

The independently copied source `src/K28AnalyticClassNumber.lean`, plus the
byte-identical canonical `TotalRealK28`, was replayed under Lean 4.36.0 with
private output and `flock 9/-j1`. Two compiler exit codes were 0, ending at
`2026-12-06T18:07:47Z`, and all ten principal raw axiom reports use only
`propext`, `Classical.choice`, `Quot.sound`. All 13 adopted maximal-order cache
hashes separately passed before compilation.

The proof uses actual signature (`r1=3`, no complex places), odd cubic degree
(torsion order two), nonzero regulator and the accepted genuine field
discriminant. The exact residue formula, division-free/quotient forms,
`Nat.card = classNumber`, class-number bound equivalence and rounding of a
rigid analytic interval were checked directly. No regulator, residue interval,
unit family or integer class-number certificate is supplied.

No ordinary generation, all-row relation, integral saturation or exact integral
kernel follows. GP/F2 numerical values are not used as new Lean inputs.
Use a fresh `REPLAY_OUT` with `bash replay.sh`.
