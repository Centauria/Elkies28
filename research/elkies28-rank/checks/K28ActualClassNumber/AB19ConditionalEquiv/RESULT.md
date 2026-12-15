# AB19: conditional presentation/class-group equivalence and trivial retraction kernel

## Statements

Module: `proof/K28AB19ConditionalEquiv.lean`.

Namespace: `Elkies28.K28AB19ConditionalEquiv`.

Let `hrows` be the actual all-row relation
`∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0`, and let
`hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21`.

1. `presentedToOrdinary_bijective_iff_presented_card_of_raw_relations_lt_two_pow_succ (hrows) (hlt)`

   `Function.Bijective (K28AB2TwoPrimary.presentedToOrdinary hrows) ↔ Nat.card Presented = 2 ^ 20`.

2. `presentedEquivOrdinary_of_raw_relations_card_lt_two_pow_succ (hrows) (hcard) (hlt)`

   `Presented ≃+ OrdinaryClassGroup28`, where `hcard : Nat.card Presented = 2 ^ 20`.

3. `presentedToOrdinary_injective_iff_presented_card_of_raw_relations_lt_two_pow_succ (hrows) (hlt)`

   `Function.Injective (K28AB2TwoPrimary.presentedToOrdinary hrows) ↔ Nat.card Presented = 2 ^ 20`.

4. `presentedToOrdinary_ker_eq_bot_iff_presented_card_of_raw_relations_lt_two_pow_succ (hrows) (hlt)`

   `(K28AB2TwoPrimary.presentedToOrdinary hrows).ker = ⊥ ↔ Nat.card Presented = 2 ^ 20`.

5. `twoPrimaryRetraction_ker_eq_bot_of_raw_relations_lt_two_pow_succ (hrows) (hlt)`

   `(K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows).ker = ⊥`.

## Proof mechanisms

- Forward direction of (1): a bijective actual presented map gives
  `Nat.card Presented = Nat.card OrdinaryClassGroup28`, and AB17 gives the
  class-group cardinality `2^20`.
- Reverse direction of (1): injectivity comes from AB10 (presented cardinality
  `2^20` plus AB6 kernel exactness); surjectivity from AB18 under the
  class-number upper bound.
- (2) is `AddEquiv.ofBijective` applied to (1).
- (3) combines (1) with AB18 surjectivity: injectivity implies bijectivity,
  and bijectivity implies injectivity; the cardinal direction is immediate
  from (1).  (4) is the kernel-triviality form of injectivity.
- For (5), AB18 gives surjectivity of the actual two-primary map
  `twoPrimaryToOrdinary`.  If a class `c` lies in the retraction kernel,
  write `c = twoPrimaryToOrdinary hrows x`; applying the retraction and its
  left-inverse property yields `x = 0`, hence `c = 0`.

## Verification

- Fresh source build: `.scratch/k28-ab19-build-03/build.log`, return code `0`,
  `PEAK_JOB_BYTES=15335297024`, `ELAPSED_SECONDS=25.884`.
- Independent audit: `.scratch/k28-ab19-audit-02/audit.log`, return code `0`,
  `PEAK_JOB_BYTES=14706667520`, `ELAPSED_SECONDS=18.895`; all five
  declarations show only `[propext, Classical.choice, Quot.sound]` in both
  `#print axioms` and `assert_axioms_only`.
- Added `K28AB19ConditionalEquiv` to `lakefile.toml`.

The source was elaborated fresh against existing AB18/AB17/AB16/AB15/AB14/
AB13/AB12/AB11/AB10/AB6/AB5/AB4/AB3/AB2 replay caches, historical
literal-fresh/split caches, and `.lake`; this is not a cold build.

## Limits

- All five theorems depend on the unproved class-number upper bound
  `classNumber < 2^21` (or on `hcard` where stated).
- No global-index certificate, odd-primary triviality, or removal of `hrows`
  is proved here.
