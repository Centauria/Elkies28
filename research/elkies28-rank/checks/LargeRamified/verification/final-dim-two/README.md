# K28 final dimension certificate

The promoted source `src/K28FinalDimTwo.lean` was compiled with Lean 4.36 by
`replay-local.ps1` (exit status 0).  Its successful log is
`K28FinalDimTwo.log` in this directory.  It contains the complete signatures and
axiom reports for:

- `chi110_actualFunctional` and `chi101_actualFunctional`, the two genuine
  localized additive class-character functionals;
- `chi110_actual_eval : ∀ i, chi110_actualFunctional (largeRamifiedClass i) =
  ![1, 0, 1] i` and `chi101_actual_eval` with `![1, 1, 0]` (the equivalent
  permutation of the requested independent 110/101 patterns);
- `dimW_eq_two : Module.finrank (ZMod 2) largeRamifiedW = 2`.

Every listed declaration has exactly the axioms `propext`, `Classical.choice`,
and `Quot.sound`.  `K28AllSmallSquares.log` records the nine actual small-fibre
inputs (2, 3, 5, 7, 11, 13, 17, 19, 48463), and the full-source even-valuation
certificates are retained in the earlier `independence` verification records.

The separate clean source-graph replay is `local-replay/independence-20261207-133832`.
It is a source/build receipt trail, not a new mathematical premise; its final
status must be checked before treating the independent replay as complete.
No `sorry`, `native_decide`, abstract substitute class group, or additional
axiom is used by the final theorem.
