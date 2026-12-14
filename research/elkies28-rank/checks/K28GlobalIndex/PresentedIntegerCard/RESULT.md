# Kernel-verified generic bridge for the global index certificate

Date: 2026-12-15. Branch: `local/k28-odd-primary-index`.

## Exact formal result

`proof/K28PresentedIntegerCard.lean` now elaborates and its four public
terminals are independently audited:

```lean
theorem presented_card_of_integerColumnEvidence :
    IntegerColumnEvidence → Nat.card Presented = 2 ^ 20

theorem presented_card_of_determinant_mul_eq
    {det d : ℤ}
    (hdet : selectedMatrix.det = det)
    (hproduct : det.natAbs = 2 ^ 20 * d.natAbs)
    (hrel : ∃ q : OrdinaryCoordinates,
      q ᵥ* selectedMatrix = d • FullData.A ⟨4, by decide⟩ ∧
      ∃ u : ℤ, ∃ v : Fin 92638 → ℤ, u * d + ∑ j, v j * q j = 1)
    (hd : 0 < d) :
    Nat.card Presented = 2 ^ 20

theorem selected_vecMul_of_sparse_complete
    {q : Nat → Int} {det : Int}
    (hchecked : ∀ column : Fin 92638,
      ∃ ts : List Term, blockOK q column.val ts det = true ∧
        (((ts.map sparseTerm).map Prod.fst).toFinset =
          columnSupport 92638 q (actualA · column.val))) :
    (fun j : Fin 92638 => q j.val) ᵥ* selectedMatrix =
      det • FullData.A ⟨4, by decide⟩

theorem selected_vecMul_of_sparse_count
    {q : Nat → Int} {det : Int} {terms : Nat → List Term}
    (hchecked : ∀ column : Fin 92638,
      blockOK q column.val (terms column.val) det = true)
    (htotal : ∑ column : Fin 92638, (terms column.val).length =
      ∑ slot : Fin 92638, if q slot.val = 0 then 0 else
        (rowProject (selectedLiteral slot)).length) :
    (fun j : Fin 92638 => q j.val) ᵥ* selectedMatrix =
      det • FullData.A ⟨4, by decide⟩
```

The paged-arithmetic interface (`SumPage.check`, `sumPage_check_sound`,
`sumPage_check_sum`, `intPageOK_sound`) is also kernel-checked. All are generic
interfaces; **none** instantiates the actual coefficient table, the actual
sparse column terms, or a numerical determinant bound. In particular this does
not prove the global index.

## Proof mechanism and repairs

- The generic inference from an integer column evidence package to
  `Nat.card Presented = 2^20` is the existing audited minor-bound route
  (`K28ActualOddPrimary.literal_presented_card_of_minor_bound`).
- The sparse full-support theorem was repaired after a stack overflow.  The
  issue was **not** a missing support premise: after `Matrix.vecMul_eq_sum`, the
  goal was `(∑ i, q ↑i • selectedMatrix i) column`, while the reused theorem has
  a scalar column sum.  The fix explicitly rewrites
  `Finset.sum_apply, Pi.smul_apply, smul_eq_mul`, so unification compares the
  displayed scalar sums without unfolding the large matrix.
- `SumPage.check` soundness now generalizes the right-hand side in the
  induction and unfolds `SumPage.values`; this fixed the node case.
- Other repairs were local: removed duplicate argument applications to the
  minor-bound theorem, replaced a failed `positivity` proof by an explicit
  nonzero product proof, and handled the negative determinant with
  `Int.natAbs_neg`.

## Verification

Fresh elaboration of the new source (not a cold build of dependencies):

```text
. \scratch\k28-a6-presented-05
RETURN_CODE=0
PEAK_JOB_BYTES=10846031872
ELAPSED_SECONDS=19.444
```

Independent audit of the fresh olean:

```text
research\elkies28-rank\checks\K28GlobalIndex\PresentedIntegerCard\Audit.lean
. \scratch\k28-presented-audit-01\audit.log
RETURN_CODE=0
PEAK_JOB_BYTES=10822275072
ELAPSED_SECONDS=19.282
```

Raw `#print axioms` and `assert_axioms_only` show:

- the four main terminals use only
  `[propext, Classical.choice, Quot.sound]`;
- `sumPage_check_sound` and `sumPage_check_sum` use only
  `[propext, Quot.sound]`.

The new source was compiled with `LEAN_PATH` pointing at a private output
directory, the historical literal cache `.scratch\k28-odd-primary-index\
literal-fresh-20261211-021215-611\build`, and the `lake env` base.  Dependencies
such as `K28ActualOddPrimary`, `K28PrimitiveIntSupport`, and the literal data
module were loaded from existing oleans; this is not a cold build.

## Remaining obligations

1. A concrete `q : OrdinaryCoordinates` and `d > 0` with a full
   `92638`-column relation `q ᵥ* selectedMatrix = d • FullData.A ⟨4, ...⟩`,
   generated/checked in bounded pages, and its primitive Bezout identity.
2. A kernel-checked selected-minor determinant nonvanishing and either the
   exact identity `selectedMatrix.det = -d * 2^20` or a strict bound
   `selectedMatrix.det.natAbs < 2^21 * d.natAbs`.  The existing external
   receipts and the modular nonzero receipts are not substitutes.
3. A proof that every omitted q slot is zero and one global support-count
   equality, if using the sparse-count interface.

Only after these inputs can `presented_card_of_integerColumnEvidence` (or
`presented_card_of_determinant_mul_eq` plus the relation) yield the global
cardinality theorem.
