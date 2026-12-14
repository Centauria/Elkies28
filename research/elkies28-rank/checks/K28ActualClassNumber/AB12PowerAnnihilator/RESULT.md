# AB12: power-of-two annihilators, odd quotient, and the class-number interface

## Exact statements

Let `R = fullMatrixRelations` and `Presented = OrdinaryCoordinates ⧸ R`.
The module `proof/K28AB12PowerAnnihilator.lean` proves, without `hrows`,
`hgen`, `hpi`, or any class-number hypothesis:

```lean
theorem presented_card_eq_two_pow_twenty_mul_odd :
    ∃ m : ℕ, Odd m ∧ Nat.card Presented = 2 ^ 20 * m

theorem presented_card_of_two_pow_nsmul_mem (K : ℕ)
    (hpow : ∀ x : OrdinaryCoordinates,
      (2 ^ K : ℕ) • x ∈ fullMatrixRelations) :
    Nat.card Presented = 2 ^ 20

theorem two_pow_nsmul_mem_fullMatrixRelations_of_rightInverse
    (K : ℕ) (C : Matrix (Fin 92638) (Fin 149155) ℤ)
    (hC : C * FullData.A =
      ((2 ^ K : ℕ) : ℤ) • (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) :
    ∀ x : OrdinaryCoordinates,
      (2 ^ K : ℕ) • x ∈ fullMatrixRelations

theorem presented_card_eq_two_pow_twenty_of_rightInverse_pow
    (K : ℕ) (C : Matrix (Fin 92638) (Fin 149155) ℤ)
    (hC : C * FullData.A =
      ((2 ^ K : ℕ) : ℤ) • (1 : Matrix (Fin 92638) (Fin 92638) ℤ)) :
    Nat.card Presented = 2 ^ 20

theorem presented_card_eq_two_pow_twenty_iff_exists_two_pow_nsmul :
    Nat.card Presented = 2 ^ 20 ↔
      ∃ K : ℕ, ∀ x : OrdinaryCoordinates,
        (2 ^ K : ℕ) • x ∈ fullMatrixRelations

theorem exists_rightInverse_pow_of_two_pow_nsmul_mem (K : ℕ)
    (hpow : ∀ x : OrdinaryCoordinates,
      (2 ^ K : ℕ) • x ∈ fullMatrixRelations) :
    ∃ C : Matrix (Fin 92638) (Fin 149155) ℤ,
      C * FullData.A =
        ((2 ^ K : ℕ) : ℤ) •
          (1 : Matrix (Fin 92638) (Fin 92638) ℤ)

theorem presented_card_eq_two_pow_twenty_iff_exists_rightInverse_pow :
    Nat.card Presented = 2 ^ 20 ↔
      ∃ (K : ℕ) (C : Matrix (Fin 92638) (Fin 149155) ℤ),
        C * FullData.A =
          ((2 ^ K : ℕ) : ℤ) •
            (1 : Matrix (Fin 92638) (Fin 92638) ℤ)
```

Under the actual all-row relations it also proves:

```lean
theorem ordinaryPi_surjective_of_presentedToOrdinary_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hf : Function.Surjective (K28AB2TwoPrimary.presentedToOrdinary hrows)) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi

theorem presentedToOrdinary_surjective_iff_ordinaryPi_surjective
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Function.Surjective (K28AB2TwoPrimary.presentedToOrdinary hrows) ↔
      Function.Surjective K28OrdinaryPresentation.ordinaryPi

theorem ordinary_classNumber_eq_two_pow_twenty_iff_ordinaryPi_surjective_of_raw_relations_presented_card
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hcard : Nat.card Presented = 2 ^ 20) :
    NumberField.classNumber K28Cubic.K = 2 ^ 20 ↔
      Function.Surjective K28OrdinaryPresentation.ordinaryPi
```

## Main mechanisms

- The odd decomposition uses the quotient by the two-primary component,
  `AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup`, and the
  Cauchy/order-two argument copied from AB5 to prove the quotient has odd
  cardinality.
- The power-of-two theorem follows from `literal_twoPrimary_card`: if every
  coordinate vector is killed by `2^K` in `Presented`, every element of the
  quotient is in its two-primary component, so that component is top and has
  cardinality `2^20`.
- The right-inverse theorem again uses the actual row coefficients `x ᵥ* C` and
  `Matrix.vecMul_vecMul`, now with an arbitrary power of two.
- Conversely, choosing row coefficient vectors for the powers of two applied to
  each standard basis vector produces an explicit matrix `C` satisfying
  `C * FullData.A = 2^K • 1`.
- The class-number equivalence follows because, under `hrows` and `hcard`,
  `presentedToOrdinary` is injective (AB10/AB6); equality of cardinalities makes
  it surjective, and surjectivity of the presented map is equivalent to
  surjectivity of the literal ordinary map.

## Verification

- Fresh source elaboration of `proof/K28AB12PowerAnnihilator.lean`:
  `.scratch/k28-ab12-build-04`, return code 0, peak job bytes
  `14,987,542,528`, elapsed `38.413 s`.
- Independent audit:
  `research/elkies28-rank/checks/K28ActualClassNumber/AB12PowerAnnihilator/Audit.lean`,
  compiled against the fresh AB12 olean in `.scratch/k28-ab12-audit-02`,
  return code 0, peak `14,706,278,400` bytes, elapsed `31.155 s`.
- Raw `#print axioms` and `assert_axioms_only` for all ten public
  declarations show only `propext`, `Classical.choice`, `Quot.sound`.

## Cache boundary

The AB12 source was elaborated fresh. Its imports (`K28AB11ExponentTwo`,
`K28AB10ClassNumber`, `K28AB4TwoPrimarySplit`, and their dependencies) were
loaded from the existing AB11/AB10/AB6/AB5/AB4/AB3/AB2 replay caches, the
historical literal-fresh cache, the four-assembly split cache, and the base
`.lake` build. This is not a cold build.

## Impact and remaining work

The result removes the restriction to exponent exactly two: any power-of-two
annihilator of the actual presentation, or any matrix certificate
`C * FullData.A = 2^K • 1`, would establish `Nat.card Presented = 2^20` and
hence the full odd-primary triviality. It also proves unconditionally that the
only remaining factor of the presentation cardinality is odd.

For the ordinary class group, under the actual row relations and
`Nat.card Presented = 2^20`, proving integral generation `hpi` is now
equivalent to proving `NumberField.classNumber K28Cubic.K = 2^20`. No numerical
determinant or global-index certificate, and no unconditional `hpi`, is
claimed here.
