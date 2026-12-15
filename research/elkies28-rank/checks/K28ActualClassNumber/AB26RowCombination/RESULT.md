# AB26: a row-combination interface for the global presentation cardinal

## Mathematical statement

Let `U : Matrix (Fin 92638) (Fin 149155) ℤ` and
`H : Matrix (Fin 92638) (Fin 92638) ℤ`.  If

* `H = U * FullData.A`,
* `H.det ≠ 0`, and
* `H.det.natAbs < 2 ^ 21` (respectively `= 2 ^ 20`),

then

```lean
Nat.card K28ModFourConsequence.Presented = 2 ^ 20.
```

The file also proves the underlying facts:

* `relationsMatrix H` is the span of the rows of `H`;
* `natCard_quotient_relationsMatrix`:
  `Nat.card (OrdinaryCoordinates ⧸ relationsMatrix H) = H.det.natAbs`
  when `H.det ≠ 0`;
* `relationsMatrix_le_fullMatrixRelations`: if `H = U * FullData.A`,
  then `relationsMatrix H ≤ fullMatrixRelations`.
* `presented_card_of_submodule_le_of_card_lt_two_pow_21`: for any
  `S ≤ fullMatrixRelations` with finite quotient of cardinal below `2 ^ 21`,
  `Nat.card Presented = 2 ^ 20`;
* `presented_equiv_twoPow_of_submodule_le_of_card_lt_two_pow_21`: the same
  hypothesis gives a genuine additive equivalence
  `Presented ≃+ (Fin 20 → ZMod 2)`;
* `presented_card_of_rowCombination_mem_lt_two_pow_21`: it suffices that every
  row of `H` is known to lie in `fullMatrixRelations`.
* `presented_equiv_twoPow_of_rowCombination_lt_two_pow_21`: the row-combination
  bound also yields `Presented ≃+ (Fin 20 → ZMod 2)`.

No numerical `U` or `H` is supplied here.  The module generalizes the
selected-row minor interface to arbitrary integral row combinations.  It is a
target format for a future unit-tape or Hermite-normal-form certificate; it
does not close A6 or A7.

## Proof mechanism

The rows of `H = U * FullData.A` are integral linear combinations of literal
rows of `FullData.A`, so the row lattice of `H` lies in `fullMatrixRelations`.
Since `H.det ≠ 0`, its rows form a basis of their row lattice, and
`Submodule.natAbs_det_basis_change` identifies the quotient cardinal with
`H.det.natAbs`.  The index of the full row lattice divides the index of the
row lattice of `H`, so it is below `2^21`.  The lower bound `2^20 ∣ Nat.card
Presented` and `literal_presented_card_of_lt_two_pow_21` then force equality.

## Lean module

`proof/K28AB26RowCombination.lean`, namespace
`Elkies28.K28AB26RowCombination`, imports `K28ActualOddPrimary`,
`K28SelectedRowLattice`, and `K28Audit.AxiomCheck`.

Public declarations include:

* `relationsMatrix`
* `natCard_quotient_relationsMatrix`
* `relationsMatrix_le_fullMatrixRelations`
* `presented_card_of_submodule_le_of_card_lt_two_pow_21`
* `presented_equiv_twoPow_of_submodule_le_of_card_lt_two_pow_21`
* `presented_card_of_rowCombination_mem_lt_two_pow_21`
* `presented_card_of_rowCombination_lt_two_pow_21`
* `presented_equiv_twoPow_of_rowCombination_lt_two_pow_21`
* `presented_card_of_rowCombination_eq_two_pow_twenty`

All new sources are sorry-free, axiom-free, and use only the standard axioms
`propext`, `Classical.choice`, `Quot.sound`.

## Verification

Fresh source elaboration:

```text
.scratch/k28-ab26-build-07/build.log
RC=0, peak job bytes 14,718,050,304, elapsed 19.685 s
```

Independent audit:

```text
.scratch/k28-ab26-audit-04/audit.log
RC=0, peak job bytes 14,703,558,656, elapsed 18.963 s
```

The audit imported the freshly produced `K28AB26RowCombination.olean`, printed
the signatures and raw axiom sets, and ran `assert_axioms_only`.  The raw
outputs are in the audit log; all eight audited claims use only `[propext,
Classical.choice, Quot.sound]`.

## Cache boundary and resources

The new module was elaborated fresh.  Its imports came from existing
`literal-fresh-20261211-021215-611` and `.lake` oleans; this is not a cold
build.  Builds used `RunLimited.py --limit-mib 24576 --cpu-rate 20`,
`LEAN_NUM_THREADS=1`, `lean -j1 -s65536 -M14000`; peak job memory was about
10.8 GiB.

## Remaining numerical input

To use `presented_card_of_rowCombination_lt_two_pow_21`, one must still
produce an actual matrix `U` and `H` together with a kernel-checkable proof of
`H = U * FullData.A`, `H.det ≠ 0`, and the strict determinant bound (or exact
`2 ^ 20`).  The external 15,746-square/9,954-square selected tapes, primitive
row relation, and strict-bound receipts remain external; none is a Lean
proof.  The result also does not by itself prove ordinary class-number
generation or the rank-28 theorem.
