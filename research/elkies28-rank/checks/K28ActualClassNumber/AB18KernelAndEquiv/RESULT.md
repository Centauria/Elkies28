# AB18: odd presented kernel and conditional two-primary equivalence

## Statements

Module: `proof/K28AB18KernelAndEquiv.lean`.

Namespace: `Elkies28.K28AB18KernelAndEquiv`.

Let `hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0`.

1. `presentedToOrdinary_ker_odd (hrows)`:
   `Odd (Nat.card (K28AB2TwoPrimary.presentedToOrdinary hrows).ker)`.

   Thus, under all-row relations alone, the kernel of the actual presented
   map is odd.  The remaining possible presentation obstruction has odd
   order; no class-number, global-index, or generation hypothesis is used.

2. `presentedToOrdinary_surjective_of_raw_relations_lt_two_pow_succ (hrows)`
   `(hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21)`:
   `Function.Surjective (K28AB2TwoPrimary.presentedToOrdinary hrows)`.

3. `twoPrimaryToOrdinary_equiv_of_raw_relations_lt_two_pow_succ (hrows) (hlt)`:
   `AddCommGroup.primaryComponent Presented 2 ≃+ OrdinaryClassGroup28`.

4. `presented_card_eq_two_pow_twenty_mul_ker_card_of_raw_relations_lt_two_pow_succ`
   `(hrows) (hlt)`:
   `Nat.card Presented = 2 ^ 20 * Nat.card (K28AB2TwoPrimary.presentedToOrdinary hrows).ker`.

The last theorem separates the actual presentation cardinality into the
already determined factor `2^20` and the odd kernel factor.  It is
conditional on the class-number upper bound; it does not prove that the
kernel is trivial.

## Proof mechanisms

- For (1), assume `2 ∣ Nat.card ker`.  Cauchy's theorem gives a nonzero
  order-two element `x` in the kernel.  Then `x` lies in the presented
  two-primary component.  AB4 applied on this component shows
  `twoPrimaryToOrdinary hrows ⟨x, _⟩ = 0`, contradicting the injectivity of
  `K28AB4TwoPrimarySplit.twoPrimaryToOrdinary_injective`.  Hence no such
  element exists, so the kernel cardinality is odd.
- For (2), AB17's `ordinaryPi_surjective` lifts any class to a coordinate
  vector; applying the quotient map and AB4's `presentedToOrdinary_mkQ`
  gives a preimage in `Presented`.
- For (3), combine AB4's injectivity of `twoPrimaryToOrdinary` with AB15's
  surjectivity under `classNumber = 2^20`, obtained from AB17/AB14.
- For (4), use surjectivity from (2), the quotient/range equivalence, and
  the Lagrange cardinality identity
  `Nat.card Presented = Nat.card (Presented ⧸ ker) * Nat.card ker`,
  together with the class-group cardinality from AB17.

## Verification

- Fresh source build:
  `.scratch/k28-ab18-build-02/build.log`, return code `0`,
  `PEAK_JOB_BYTES=15339937792`, `ELAPSED_SECONDS=34.336`.
- Independent audit:
  `.scratch/k28-ab18-audit-01/audit.log`, return code `0`,
  `PEAK_JOB_BYTES=14706569216`, `ELAPSED_SECONDS=24.888`.
  The audit file `Audit.lean` imports the fresh AB18 olean and the project
  `K28Audit.AxiomCheck`; all four `#print sig`, `#print axioms`, and
  `assert_axioms_only` outputs show only
  `[propext, Classical.choice, Quot.sound]`.
- Added `K28AB18KernelAndEquiv` to `lakefile.toml`.

The source was elaborated fresh.  Its imports were loaded from existing
AB17/AB15/AB14/AB13/AB12/AB11/AB10/AB6/AB5/AB4/AB3/AB2 replay caches, the
historical literal-fresh and split caches, and `.lake`; this is therefore not
a cold build of the project.

## Limits and open issues

- The odd kernel theorem does not identify the odd kernel cardinality with
  `1`.
- A6 (integer global index `Nat.card Presented = 2^20`) and A7 (exact
  ordinary class number) remain open.
- A5 terminal verification still awaits the real
  `NonScalar.GeneratedAggregates.R000000R133640.olean`; AB9 was not claimed
  as verified here.
