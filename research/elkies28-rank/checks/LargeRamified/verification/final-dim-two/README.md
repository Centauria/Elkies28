# K28 final dimension certificate

The promoted source `src/K28FinalDimTwo.lean` and its audit source
`src/K28FinalAudit.lean` were compiled with Lean 4.36.  The audit source prints
the complete signatures and axiom reports for the declarations below; raw
machine-specific logs are intentionally not tracked.

- `chi110_actualFunctional` and `chi101_actualFunctional`, the two genuine
  localized additive class-character functionals;
- `chi110_actual_eval : ∀ i, chi110_actualFunctional (largeRamifiedClass i) =
  ![1, 0, 1] i` and `chi101_actual_eval` with `![1, 1, 0]` (the equivalent
  permutation of the requested independent 110/101 patterns);
- `dimW_eq_two : Module.finrank (ZMod 2) largeRamifiedW = 2`.

Every listed declaration has exactly the axioms `propext`, `Classical.choice`,
and `Quot.sound`, as printed by `K28FinalAudit.lean`.  The nine actual
small-fibre inputs (2, 3, 5, 7, 11, 13, 17, 19, 48463) are assembled in
`src/K28AllSmallSquares.lean`; the full-source even-valuation certificates are
in `src/K28ActualEvenValuations.lean` and the tracked norm-certificate sources.

For an independent check of the final theorem and its audit, run from the
repository root: `./research/elkies28-rank/checks/LargeRamified/replay-final-audit.ps1`.
Use `-DependencyPackage <path>` and optionally `-Jobs <n>` to select the pinned
dependency installation and parallelism.
This targets `K28FinalAudit`; the underlying graph script also accepts
`-Target K28FinalDimTwo`.  After a completed run,
`extend-final-audit.ps1 -RunDirectory <local-replay-run>` verifies the saved
source/artifact hashes and compiles only the additional audit module.  The
replay writes machine-specific logs only under ignored local replay/output
paths; they are not mathematical premises or required source inputs.
No `sorry`, `native_decide`, abstract substitute class group, or additional
axiom is used by the final theorem.
