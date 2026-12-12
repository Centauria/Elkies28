# Selected-row reduction

## Result

The conditional selected-row reduction is implemented in
`proof/K28SelectedRowReduction.lean` and compiles from whole source.  It makes no
unconditional selected-kernel, rank, prefix-relation, evaluation-generation, or
ordinary-Pi-surjectivity claim.

The selected map at source lines 31-35 is the first 77,103 rows followed by the
15,515 scalar rows beginning at row 133,640.  The actual matrix at lines 72-73
is `Amod.submatrix selectedRow id`.

## Build evidence

Successful command, run from `D:\Spaces\Lean\Elkies28-line1`:

```text
lake env lean -j1 proof/K28SelectedRowReduction.lean
```

`build-02.log` is the complete successful output and ends with
`ACTUAL_EXIT_CODE=0` at log line 66.  It contains the `#print sig` output for
`selectedRow`, `selectedRowsOrdinaryRelations`, `S`, and all eight main theorems, plus
successful `assert_axioms_only` checks for all eight main theorems.  The allowed axiom set in every case is exactly `propext`,
`Classical.choice`, and `Quot.sound`.

The earlier `build-01.log` is intentionally retained and ends with
`ACTUAL_EXIT_CODE=1` at line 61.  Its elaboration failures at then-current
source lines 64, 65, and 79 were maximum-recursion-depth failures.  It is not a
successful build.  Raising the elaboration recursion/heartbeat limits at final
source lines 5-7 fixed those failures; the final build has no errors.

No lakefile or existing proof was edited.  No massive GF2/Smith/Nmod
computation was launched.  Lean processes were run sequentially with `-j1`.

## Proved implications and their assumptions

1. `selectedRowsOrdinaryRelations_tail`, source lines 52-57: for selected index
   `k` with `77103 ≤ k.val`, the selected ordinary-Pi row vanishes.  This invokes
   `Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows`; it is independent
   of any selected kernel inclusion.
2. `selectedRowsOrdinaryRelations_of_prefix`, source lines 61-69: the selected
   row relation family follows from an explicitly supplied prefix proof
   `hprefix`; the scalar tail is filled by item 1.  The prefix proof itself is
   not supplied.
3. `selected_S_mulVec_characterEvaluation`, source lines 77-83: supplied selected
   ordinary relations prove all selected localized row equations for each actual
   character.  Each row uses
   `Amod_mulVec_characterEvaluation_coordinate_of_row`, hence indirectly the
   actual character sum; no ordinary-Pi surjectivity or integral-kernel
   completeness is used.
4. `localizedRowRelations_of_selectedRows`, source lines 88-95: the full
   localized-row obligation follows from selected ordinary relations **and**
   the separate genuine premise
   ```lean
   hkernel : ∀ x : Fin 92638 → ZMod 2, S.mulVec x = 0 → Amod.mulVec x = 0.
   ```
   Character equations are not used to manufacture `hkernel`.
5. `characterEvaluation_range_le_Nrange_of_selectedRows`, source lines 99-104:
   the evaluated-character range lies in the Nmod range, through the derived
   full localized rows and existing `K28TwoLocal.ker_eq_Nrange`.
6. `finrank_V0_le_fifteen_add_evaluationKernel_of_selectedRows`, source lines
   108-114: the real small-localized square-class finrank is at most `15 + δ`,
   where `δ = finrank (ZMod 2) (LinearMap.ker characterEvaluation)`.
   The independent existing five-small-prime restriction and its rank proof are
   consumed through `K28LocalizedWeakEndpoint`; no row-family arithmetic rank is
   asserted.
7. `rank_elkies28_le_twenty_eight_add_evaluationKernel_of_selectedRows`, source
   lines 117-123: with the same `hkernel` and selected row hypotheses, the
   original Elkies curve point-group finrank is at most `28 + δ`.
8. `rank_elkies28_of_selectedRows_and_zero_evaluationKernel`, source lines
   127-133: with those hypotheses plus the additional explicit premise
   `hdefect : LinearMap.ker characterEvaluation = ⊥`, the original finrank is
   exactly 28 via the existing localized-row zero-kernel endpoint and ultimately
   `K28LocalizedSmallEndpoint.rank_elkies28_of_small_class15`.

The audit commands for the actual original-rank upper-defect and exact consumer
are at source lines 156-157, with their signatures printed at lines 147-148.
The successful evidence is at `build-02.log` lines 30-41 and 60-66.

## Last mathematical gaps

The exact remaining source interface for the upper bound is the pair of
assumptions at source lines 118-119 (`hkernel` and
`hrows : selectedRowsOrdinaryRelations`).  To assemble `hrows` from separate
arithmetic inputs, the only additional row obligation is `hprefix` at lines
62-64.  Thus the last mathematical gaps are:

- certify the genuine selected-to-full right-kernel inclusion at line 89/118;
- prove the external 77,103-row prefix relations at lines 62-64;
- for exact rank 28 only, additionally prove the evaluation kernel is zero at
  line 130.

The exploratory prefix selection is not certified by this module.  In
particular, this module does not prove that adding the scalar tail gives enough
rank for `hkernel`.  Consequently the row-count reduction has no unconditional
arithmetic consequence here: it becomes usable only after a valid `hkernel` is
provided.
