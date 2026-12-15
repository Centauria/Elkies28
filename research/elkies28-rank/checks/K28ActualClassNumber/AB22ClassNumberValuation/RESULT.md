# AB22: mod-two generation and the 2-adic valuation of the class number

## Statement

Module: `proof/K28AB22ClassNumberValuation.lean`.

Namespace: `Elkies28.K28AB22ClassNumberValuation`.

Let `hrows` be the actual all-row relation
`∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0`.

The module proves three public theorems depending only on `hrows`:

```text
classGroup_factorization_two_eq_twenty_add_range_quotient (hrows) :
  (Nat.card OrdinaryClassGroup28).factorization 2 =
    20 + (Nat.card (OrdinaryClassGroup28 ⧸
      (K28AB2TwoPrimary.presentedToOrdinary hrows).range)).factorization 2

ordinaryPiModTwo_surjective_iff_card_factorization_two (hrows) :
  Function.Surjective (ordinaryPiModTwo ordinaryPrime) ↔
    (Nat.card OrdinaryClassGroup28).factorization 2 = 20

ordinaryPiModTwo_surjective_iff_classNumber_factorization_two (hrows) :
  Function.Surjective (ordinaryPiModTwo ordinaryPrime) ↔
    (NumberField.classNumber K28Cubic.K).factorization 2 = 20
```

No `hgen`, `hpi`, `hcard`, class-number upper bound, determinant, integral
generation, or global-index certificate is assumed.

## Proof mechanisms

- AB18 gives `Odd (Nat.card (presentedToOrdinary hrows).ker)`.
- AB16 gives `(Nat.card Presented).factorization 2 = 20`.
- `AddSubgroup.card_ker_mul_card_range` and multiplicativity of
  `Nat.factorization` then give
  `(Nat.card (presentedToOrdinary hrows).range).factorization 2 = 20`.
- `AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup` and multiplicativity
  of `Nat.factorization` give the exact valuation identity: the class group's
  `2`-adic valuation is `20` plus the valuation of the range quotient.
- For the forward equivalence, AB5's
  `ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective`
  gives the class-number valuation, converted to the group cardinality by
  `K28AnalyticClassNumber.natCard_ordinaryClassGroup`.
- For the converse, the valuation identity forces the range quotient to have
  `2`-adic valuation zero. Since it is finite, it has odd order, and AB21's
  `ordinaryPiModTwo_surjective_iff_range_quotient_odd` yields mod-two
  surjectivity.

## Verification

- Final fresh source build: `.scratch/k28-ab22-build-02/build.log`, return code
  `0`, `PEAK_JOB_BYTES=14720200704`, `ELAPSED_SECONDS=20.139`.
- Independent audit: `.scratch/k28-ab22-audit-01/audit.log`, return code `0`,
  `PEAK_JOB_BYTES=14707412992`, `ELAPSED_SECONDS=26.993`.
- Raw `#print axioms` and `assert_axioms_only` for all three public theorems
  show only `[propext, Classical.choice, Quot.sound]`.
- Added `K28AB22ClassNumberValuation` to `lakefile.toml` after AB21.

## Cache and build boundary

The AB22 source was elaborated fresh; imports came from existing AB21/AB20/
AB19/AB18/AB17/AB16/AB15/AB14/AB13/AB12/AB11/AB10/AB6/AB5/AB4/AB3/AB2 replay
caches, historical literal-fresh/split caches, `K28AnalyticClassNumber`, and
the `.lake` base. This is not a cold build. No B/E workspace was modified.

## Limits

- The `2`-adic valuation of the class number is characterized equivalent to
  mod-two generation, but that valuation is still not proved to equal twenty.
- It does not prove `Nat.card Presented = 2^20`, odd-primary triviality,
  integral generation, or the ordinary class number.
- A5's AB9 terminal remains blocked on the real generated aggregate olean;
  A6's numerical determinant/global-index certificate remains open.
