# AB20: odd kernel and odd range quotient for the actual presented map

## Statements

Module: `proof/K28AB20OddCokernel.lean`.

Namespace: `Elkies28.K28AB20OddCokernel`.

Let `hrows` be the actual all-row relation
`∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0`.

1. `presentedToOrdinary_range_quotient_odd (hrows)`
   `(hgen : Function.Surjective (ordinaryPiModTwo ordinaryPrime))`
   proves
   `Odd (Nat.card (OrdinaryClassGroup28 ⧸
     (K28AB2TwoPrimary.presentedToOrdinary hrows).range))`.

2. `presented_card_mul_range_quotient_card_eq_class_card_mul_ker_card (hrows)`
   proves
   `Nat.card Presented * Nat.card (OrdinaryClassGroup28 ⧸
      (K28AB2TwoPrimary.presentedToOrdinary hrows).range) =
    Nat.card OrdinaryClassGroup28 *
      Nat.card (K28AB2TwoPrimary.presentedToOrdinary hrows).ker`.

3. `presentedToOrdinary_ker_and_range_quotient_odd (hrows) (hgen)`
   combines AB18's `presentedToOrdinary_ker_odd` with (1), proving that both
   the kernel and the range quotient have odd cardinality.

No hpi, hcard, class-number upper bound, determinant, global-index, or
class-number equality is assumed. Only `hrows` and (for the odd statements)
the real mod-two generation hypothesis `hgen` are used.

## Proof mechanisms

- For a finite additive group `D`, if doubling is surjective, then doubling is
  injective by finiteness. If `|D|` were even, Cauchy's theorem for `p = 2`
  would produce an element `x ≠ 0` with `2 • x = 0`, contradicting injectivity
  of doubling at `0`; hence `|D|` is odd.
- The private quotient lemma shows that if
  `f : P →+ C` is surjective modulo the doubling subgroup of `C`, then every
  `c : C` has the form `c = f p + 2 • u`. In the quotient
  `D = C ⧸ f.range`, this says every class is a double, so the finite-doubling
  lemma applies and `|D|` is odd.
- For the actual presented map `f`, AB4's range equality
  `range_twoPrimaryModTwo_eq_range_ordinaryPiModTwo_of_raw_relations` together
  with `hgen` makes `f` surjective on `C/2C`. Thus the quotient lemma applies.
- The cardinal identity is the exact-sequence identity
  `|P| = |ker f| * |range f|`, `|C| = |C/range f| * |range f|`, followed by
  associativity/commutativity of multiplication in `ℕ`.

## Verification

- Fresh source build: `.scratch/k28-ab20-build-04/build.log`, return code `0`,
  `PEAK_JOB_BYTES=14720004096`, `ELAPSED_SECONDS=18.088`.
- Independent audit: `.scratch/k28-ab20-audit-01/audit.log`, return code `0`,
  `PEAK_JOB_BYTES=14706614272`, `ELAPSED_SECONDS=20.096`.
- All three public declarations show only
  `[propext, Classical.choice, Quot.sound]` in both the raw `#print axioms`
  output and `assert_axioms_only`.
- Added `K28AB20OddCokernel` to `lakefile.toml` after AB19.

## Cache and build boundary

The AB20 source was elaborated fresh. Its imports were loaded from existing
oleans: AB19/AB18/AB17/AB16/AB15/AB14/AB13/AB12/AB11/AB10/AB6/AB5/AB4/AB3/AB2
replay caches, the historical `literal-fresh-20261211-021215-611` and
`four-assembly-20261211-014326-441/split` caches, and the `.lake` base.
This is not a cold build. No B/E workspace was modified.

## Limits

- `hgen` remains an assumption in this branch (E reports an unconditional hgen
  in its own branch, but it is not merged or imported here).
- The exact cardinality identity does not determine either odd cardinality and
  does not prove `Nat.card Presented = 2^20`, odd-primary triviality, or the
  ordinary class number.
- A6's numerical determinant/global-index certificate and A7's class-number
  upper bound remain open; A5's AB9 terminal still awaits the real generated
  aggregate olean.
