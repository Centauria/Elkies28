# Selected-minor interface for the actual global index

## Verdict

【Lean 条件已证】A selected `92638 × 92638` maximal minor with nonzero
determinant and absolute determinant `< 2^21` forces
`Nat.card Presented = 2^20`.

The numerical selected-minor determinant certificate is not supplied here.
This module only proves the generic implication from such a minor to the
actual quotient cardinal.

## Statements

`Elkies28.K28SelectedMinorCard.presented_card_of_selected_minor_lt_two_pow_21`

```lean
theorem presented_card_of_selected_minor_lt_two_pow_21
    (s : Fin 92638 → Fin 149155)
    (hdet : (selectedMatrix s).det ≠ 0)
    (hupper : (selectedMatrix s).det.natAbs < 2 ^ 21) :
    Nat.card Presented = 2 ^ 20
```

`Elkies28.K28SelectedMinorCard.presented_card_of_selected_minor_eq_two_pow_twenty`

```lean
theorem presented_card_of_selected_minor_eq_two_pow_twenty
    (s : Fin 92638 → Fin 149155)
    (hdet : (selectedMatrix s).det ≠ 0)
    (hcard : (selectedMatrix s).det.natAbs = 2 ^ 20) :
    Nat.card Presented = 2 ^ 20
```

## Proof mechanism

1. `K28SelectedRowLattice.natCard_fullMatrixRelations_dvd_selected_det`
   proves `Nat.card Presented ∣ |det selectedMatrix s|`.
2. Nonzero determinant gives a positive divisor, hence
   `Nat.card Presented ≤ |det selectedMatrix s| < 2^21`.
3. `K28ActualOddPrimary.literal_presented_card_of_lt_two_pow_21` combines
   this upper bound with the proved lower bound
   `2^20 ∣ Nat.card Presented` and yields equality.

No primitive row relation, no class-number assumption, and no generation
hypothesis is used. The module is a cleaner sufficient interface than the
earlier primitive-minor bridge, but it still needs an actual kernel-checkable
minor determinant.

## Verification

Fresh source elaboration:

- output `.scratch/k28-minor-card-04/K28SelectedMinorCard.olean`
- `RETURN_CODE=0`
- peak job bytes `10,766,508,032`
- elapsed `20.459 s`
- imported `K28ActualOddPrimary`, `K28SelectedRowLattice`, and
  `K28Audit.AxiomCheck` from the historical literal-fresh replay cache and
  `.lake`; this is not a cold build.

Independent audit:

- `research/elkies28-rank/checks/K28GlobalIndex/SelectedMinorCard/Audit.lean`
- raw `#print sig`, `#print axioms`, and `assert_axioms_only` outputs are
  recorded in the audit log for this component.

Axioms: only `[propext, Classical.choice, Quot.sound]`.

## Cache boundary and limits

- The module itself was elaborated fresh from source.
- Its imported `K28ActualOddPrimary` olean came from
  `.scratch/k28-odd-primary-index/literal-fresh-20261211-021215-611/build`.
- No actual selected-minor determinant has been formalized; therefore A6 is
  not solved.
- The full `FullData.A` row reduction probes remain external scratch
  computations and are not used as Lean proof terms.
