# AB23: equivalent forms of ordinary mod-two generation

## Statements

Module: `proof/K28AB23ModTwoEquivalents.lean`.

Namespace: `Elkies28.K28AB23ModTwoEquivalents`.

Let `hrows` be the actual all-row relation
`∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0`.

The module proves six public theorems:

```text
ordinaryPiModTwo_surjective_iff_twoRank_eq_twenty (hrows) :
  Surjective (ordinaryPiModTwo ordinaryPrime) ↔
    ClassCount.twoRank OrdinaryClassGroup28 = 20

ordinaryPiModTwo_surjective_iff_hiddenDim_eq_zero (hrows) :
  Surjective (ordinaryPiModTwo ordinaryPrime) ↔ hiddenDim = 0

classNumber_factorization_two_iff_not_two_pow_succ_dvd :
  (NumberField.classNumber K28Cubic.K).factorization 2 = 20 ↔
    ¬ 2^21 ∣ NumberField.classNumber K28Cubic.K

ordinaryPiModTwo_surjective_iff_classNumber_not_two_pow_succ_dvd (hrows) :
  Surjective (ordinaryPiModTwo ordinaryPrime) ↔
    ¬ 2^21 ∣ NumberField.classNumber K28Cubic.K

twoRank_eq_twenty_iff_classNumber_factorization_two (hrows) :
  ClassCount.twoRank OrdinaryClassGroup28 = 20 ↔
    (NumberField.classNumber K28Cubic.K).factorization 2 = 20

hiddenDim_eq_zero_iff_twoRank_eq_twenty (hrows) :
  hiddenDim = 0 ↔ ClassCount.twoRank OrdinaryClassGroup28 = 20
```

The third theorem is unconditional.  All others depend only on `hrows`.
No `hgen`, `hpi`, `hcard`, class-number upper bound, determinant, or
global-index certificate is assumed.

## Proof mechanisms

- AB5 gives the forward implication `hgen → twoRank = 20`.
- AB1 gives `finrank(range ordinaryPiModTwo) = 20` under `hrows`; combining
  with `TwoRankQuotient.finrank_quotient_range_eq_twoRank` and
  `Submodule.eq_top_of_finrank_eq` gives the reverse implication.
- `hiddenDim_add_range_finrank` and the AB1 dimension formula give the
  `hiddenDim` equivalences.
- `K28ActualTwoTorsionShort` proves the unconditional lower bound
  `2^20 ∣ classNumber`.  Together with the prime-power factorization
  characterization, this gives
  `factorization 2 = 20 ↔ ¬ 2^21 ∣ classNumber`.
- AB22 identifies `hgen` with `classNumber.factorization 2 = 20`, yielding the
  remaining equivalences.

## Verification

- Final fresh source build: `.scratch/k28-ab23-build-02/build.log`, return code
  `0`, `PEAK_JOB_BYTES=14719143936`, `ELAPSED_SECONDS=18.532`.
- Independent audit: `.scratch/k28-ab23-audit-01/audit.log`, return code `0`,
  `PEAK_JOB_BYTES=14707556352`, `ELAPSED_SECONDS=19.777`.
- Raw `#print axioms` and `assert_axioms_only` for all six public declarations
  show only `[propext, Classical.choice, Quot.sound]`.
- Added `K28AB23ModTwoEquivalents` to `lakefile.toml` after AB22.

## Cache and build boundary

The AB23 source was elaborated fresh; imports came from existing AB22/AB21/
AB20/AB19/AB18/AB17/AB16/AB15/AB14/AB13/AB12/AB11/AB10/AB6/AB5/AB4/AB3/AB2
replay caches, `K28AB1Final`, `K28HiddenDimension`,
`K28ActualTwoTorsionShort`, historical literal-fresh/split caches, and the
`.lake` base.  This is not a cold build.  No B/E workspace was modified.

## Limits

- These are equivalent formulations, not proofs of any missing numerical
  input.  In particular the class number and global index remain unproved.
- A5's AB9 terminal remains blocked on the real generated aggregate olean;
  A6's numerical determinant/global-index certificate remains open.
