# AB24: the actual retraction kernel and the ordinary class number

## Statement

For the actual signed presentation (`FullData.A`, `Presented`,
`OrdinaryClassGroup28`) and

`hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0`,

the actual retraction kernel
`D := (K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows).ker` controls the
ordinary class number:

1. `NumberField.classNumber K28Cubic.K = 2 ^ 20 * Nat.card D`.
2. `(NumberField.classNumber K28Cubic.K).factorization 2 =
   20 + (Nat.card D).factorization 2`.
3. `Function.Surjective (ordinaryPiModTwo ordinaryPrime) ↔
   Odd (Nat.card D)`.

No generation, cardinality, determinant, or class-number value is assumed.
The results use only `hrows`.

## Lean module

`proof/K28AB24RetractionKernel.lean`

Declarations:

- `ordinary_classNumber_eq_two_pow_twenty_mul_retraction_ker_card`
- `ordinary_classNumber_factorization_two_eq_twenty_add_retraction_ker_factorization`
- `ordinaryPiModTwo_surjective_iff_retraction_ker_odd`

## Proof mechanism

The class-number formula composes AB4's actual split
`ordinaryTwoPrimarySplit hrows` with `Nat.card_prod` and
`literal_twoPrimary_equiv` (cardinality `2^20`).  The factorization identity
uses multiplicativity of `Nat.factorization` and
`Nat.factorization_pow_self Nat.prime_two`.  Finally, AB22 identifies mod-two
generation with `(classNumber).factorization 2 = 20`, so the factorization
identity is equivalent to the retraction kernel being odd.

## Audit and build

- Fresh module build: `.scratch/k28-ab24-build-07/build.log`
  - `RETURN_CODE=0`, `PEAK_JOB_BYTES=14,721,708,032`,
    `ELAPSED_SECONDS=17.567`.
  - All three raw `#print axioms` and `assert_axioms_only` outputs report
    only `[propext, Classical.choice, Quot.sound]`.
- Independent audit: `Audit.lean` in this directory. The accompanying audit
  replay (`.scratch/k28-ab24-audit-01/audit.log`) returned `RETURN_CODE=0`,
  `PEAK_JOB_BYTES=14,705,217,536`, `ELAPSED_SECONDS=18.918`, and again
  reported only `[propext, Classical.choice, Quot.sound]` for all three
  declarations.

## Cache boundary

The AB24 source was elaborated fresh.  Imports were loaded from existing
AB2-AB23 replay caches, historical literal-fresh/four-assembly caches, and
the `.lake` base.  This is not a cold build.

## Open issues

The theorem is conditional on `hrows`.  The A5 terminal aggregate olean is
still absent, and the A6 integer global-index certificate and A7
unconditional ordinary class number remain open.
