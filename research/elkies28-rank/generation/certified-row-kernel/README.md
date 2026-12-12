# Certified Krylov-row right-kernel reduction

## Scope and final verification

Lean source: `proof/K28CertifiedRowKernel.lean` (323 lines). No prior proof module, lakefile, route-A file, or other repository proof was edited.

Final whole-source command, run from `D:\Spaces\Lean\Elkies28-line1`:

```
lake env lean -j1 proof/K28CertifiedRowKernel.lean
```

Final log: `build-06.log`, with actual `ACTUAL_EXIT_CODE=0` at line 63. The only warning is the non-fatal definition-of-a-proposition linter warning for `checkedFrame` at source line 101. All twelve `assert_axioms_only` checks pass using exactly `propext`, `Classical.choice`, and `Quot.sound`; none reports `sorryAx` or any additional axiom. Final source SHA-256: `31DFACC8F57BB5CD5CE15DB58421C3878432B499AA2B84749E461F80B9FF5E41`.

Earlier logs are deliberately retained, but are not green: builds 01–04 have nonzero exits during elaboration/index-alignment fixes. Build 05 is the first successful full proof/audit; build 06 repeats it after adding the range-consumer signature print.

## Actual certified family and rank proof

- `proof/K28CertifiedRowKernel.lean:100-117`: `checkedFrame` packages existing `partition_all`, `pivots_all`, and `residuals_all`; `certifiedRow : Fin (p + d) → Fin rows` uses `Fin.addCases` on pivot and residual rows, and `R = Amod.submatrix certifiedRow id`. Here `p=83418`, `d=9200`, and `p+d=92618` (the equality is discharged on small constants at line 189).
- Pivot row sources and residual row sources are not guessed labels: they are respectively `KrylovData.pivotRow` and `KrylovData.residualRow` wrapped with their existing `rowCertOK` bounds.
- `proof/K28CertifiedRowKernel.lean:86-91` recreates the private FinalLogic row derivation using public `project_row_eq_sparse`, `FullData.keep_injective`, `PackedCSR.rowOK_unique`, and `covers`. Pivot/residual selected signed-row equalities are at lines 119-129.
- `proof/K28CertifiedRowKernel.lean:133-190` directly invokes generic `rank_ge_of_circuit_bits_key` **on R**, with `Fin.castAdd` and `Fin.natAdd` as selected pivot/residual embeddings. It does not derive selected rank from `Elkies28.FinalProof.rank_ge_92618` or from a full-matrix kernel assertion.
- `proof/K28CertifiedRowKernel.lean:193-197` instantiates the existing `PivotPackets.lookup`, Padé/Bézout, circuit, partition, pivot, and residual certificates. There is no new elimination, Nmod computation, GF2/Smith run, large `decide`, `native_decide`, `sorry`, `admit`, or new axiom. The three `decide +kernel` uses certify only the small dimension equalities (`p+d+q=n`, `N=2*d-1`, and `p+d=92618`).

## Kernel equality and consumer chain

- `proof/K28CertifiedRowKernel.lean:200-208`: rank-nullity and `92618 ≤ R.rank` give `finrank ker R ≤ 20`.
- `proof/K28CertifiedRowKernel.lean:211-219`: restriction of any full-matrix right-kernel vector gives `range Nmod.mulVecLin ≤ ker R.mulVecLin`. The full-kernel parametrization used here is existing `K28TwoLocal.ker_eq_Nrange`.
- `proof/K28CertifiedRowKernel.lean:221-238`: `Submodule.eq_of_le_of_finrank_le`, existing `K28TwoLocal.Nrange_finrank = 20`, and the selected-rank nullity bound prove `ker R = range Nmod = ker Amod`. Hence `R.mulVec x = 0 → Amod.mulVec x = 0` is a theorem, not an `hkernel` assumption.
- `proof/K28CertifiedRowKernel.lean:241-260`: assuming only `certifiedRowRelations` on this actual family, selected ordinary-Pi relations become selected actual character equations via `Amod_mulVec_characterEvaluation_coordinate_of_row`. The proved kernel inclusion yields all localized row equations.
- `proof/K28CertifiedRowKernel.lean:262-283`: range inclusion, the `15 + δ` localized class-group bound, and original rational-point finrank bound `≤ 28 + δ`, where `δ = Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation)`.
- `proof/K28CertifiedRowKernel.lean:285-291`: with the additional explicit assumption `LinearMap.ker characterEvaluation = ⊥`, exact original rank 28 follows through `K28LocalizedWeakEndpoint`.
- Final signatures are printed at source lines 296-310; standard-three-axiom audits are at lines 312-323.

## Remaining explicit inputs / last mathematical gaps

There is no unresolved kernel or rank-theorem gap in this module. The conditional arithmetic inputs remain exactly:

1. `certifiedRowRelations` at `proof/K28CertifiedRowKernel.lean:241-243`: every actual Krylov-selected signed row must satisfy `K28OrdinaryPresentation.ordinaryPi (FullData.A.row (certifiedRow k)) = 0`. The module does not prove these arithmetic relations and does not relabel the earlier prefix/scalar-tail hypotheses as this family.
2. For the rank-28 exact statement only, a zero evaluation kernel (`hdefect`) at `proof/K28CertifiedRowKernel.lean:287-291`. Without it, only the genuine upper-defect bounds are concluded.

There is no unconditional claim about ordinary-Pi surjectivity or generation, and ordinary-Pi surjectivity is never equated with generation.

## External source-row distinction

Lead's external inspection (`ProbeRows.lean`, `probe-rows.stdout.log`, lead-reported RC0) lists 92,618 Krylov source rows: 56,541 below 77,103; 8,382 at least 133,640; 27,695 in between; and none out of range. This is inspection output, not a rank/arithmetic theorem. Accordingly, this module makes no prefix or scalar-tail identity assertion. Any scalar-tail arithmetic split for the new family must test the actual `certifiedRow k` source value against 133,640, not the selected index against 77,103.
