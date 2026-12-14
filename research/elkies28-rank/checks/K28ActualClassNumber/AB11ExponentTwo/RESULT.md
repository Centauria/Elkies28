# AB11: the exponent-two form of the presented cardinality

## Exact statements

Let `R = fullMatrixRelations` be the ℤ-span of the 149,155 actual signed rows
of `FullData.A`, and let `Presented = OrdinaryCoordinates ⧸ R`.

The module `proof/K28AB11ExponentTwo.lean` proves, without any all-row
hypothesis, ordinary generation hypothesis, class-number value, or global-index
assumption:

```lean
theorem two_nsmul_mem_fullMatrixRelations_of_presented_card
    (hcard : Nat.card Presented = 2 ^ 20) :
    ∀ x : OrdinaryCoordinates, (2 : ℕ) • x ∈ fullMatrixRelations

theorem presented_card_of_two_nsmul_mem
    (h2 : ∀ x : OrdinaryCoordinates, (2 : ℕ) • x ∈ fullMatrixRelations) :
    Nat.card Presented = 2 ^ 20

theorem presented_card_eq_two_pow_twenty_iff_two_nsmul :
    Nat.card Presented = 2 ^ 20 ↔
      ∀ x : OrdinaryCoordinates, (2 : ℕ) • x ∈ fullMatrixRelations

theorem two_nsmul_mem_fullMatrixRelations_of_rightInverse
    (C : Matrix (Fin 92638) (Fin 149155) ℤ)
    (hC : C * FullData.A =
      (2 : ℤ) • (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) :
    ∀ x : OrdinaryCoordinates, (2 : ℕ) • x ∈ fullMatrixRelations

theorem presented_card_eq_two_pow_twenty_of_rightInverse
    (C : Matrix (Fin 92638) (Fin 149155) ℤ)
    (hC : C * FullData.A =
      (2 : ℤ) • (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) :
    Nat.card Presented = 2 ^ 20
```

The first equivalence uses only the verified literal two-primary structure
`K28ActualModFourMath.literal_twoPrimary_card` and
`K28AB2TwoPrimary.presented_twoPrimary_exp_two`. The right-inverse theorem
supplies the coefficient vector `x ᵥ* C` for every doubled coordinate vector.

## Verification

- Fresh source elaboration of `proof/K28AB11ExponentTwo.lean`:
  `.scratch/k28-ab11-build-03`, return code 0, peak job bytes
  `14,985,211,904`, elapsed `35.664 s`.
- Independent audit:
  `research/elkies28-rank/checks/K28ActualClassNumber/AB11ExponentTwo/Audit.lean`,
  compiled against the fresh AB11 olean.
- Raw `#print axioms` and `assert_axioms_only` for all five declarations show
  only `propext`, `Classical.choice`, `Quot.sound`.

## Cache boundary

The AB11 source was elaborated fresh. Its imports (`K28AB2TwoPrimary`,
`K28ActualModFourMath`, `K28AB1Final`, and supporting modules) were loaded from
the existing AB2 replay cache, the historical literal-fresh cache, the
four-assembly split cache, and the base `.lake` build. This is not a cold
build. No statement in this module claims the numerical global index or the
ordinary class number.

## Limits

The right-inverse interface is a target for a compact integer certificate; no
matrix `C` satisfying `C * FullData.A = 2 • 1` has yet been kernel-checked.
External arithmetic claims remain external.
