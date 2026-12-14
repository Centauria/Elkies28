# AB21: mod-two generation iff the actual range quotient is odd

## Statement

Module: `proof/K28AB21ModTwoGenerationIff.lean`.

Namespace: `Elkies28.K28AB21ModTwoGenerationIff`.

Let `hrows` be the actual all-row relation
`∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0`.

`ordinaryPiModTwo_surjective_iff_range_quotient_odd (hrows)` proves

```text
Function.Surjective
    (K28OrdinarySemanticCompat.ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime)
  ↔
Odd (Nat.card (OrdinaryClassGroup28 ⧸
  (K28AB2TwoPrimary.presentedToOrdinary hrows).range))
```

Only the actual all-row relation `hrows` is assumed. No `hgen`, `hpi`, `hcard`,
class-number upper bound, determinant, or global-index certificate is used.

## Proof mechanisms

- Forward direction: AB20 `presentedToOrdinary_range_quotient_odd`.
- Converse: if the quotient by the actual presented map's range has odd order,
  then doubling is surjective on that finite quotient (proved via additive
  order/Cauchy and finiteness). Hence every class `c : OrdinaryClassGroup28`
  can be written as `f p + 2 • u` for some presented `p` and class `u`.
  Reducing modulo `2C`, the class of `c` is the class of `f p`. Since every
  presented element is the class of an integer vector `v`, AB4's
  `modTwoQuot_presentedToOrdinary_mkQ` identifies that mod-two class with
  `ordinaryPiModTwo (rawRowModTwo v)`. Thus `ordinaryPiModTwo` is surjective.

The private helper `double_surjective_of_odd_card` proves that in a finite
additive group of odd order, `2 • ·` is injective (an order-two kernel element
would divide the odd group order) and therefore surjective by finiteness.

## Verification

- Final fresh source build: `.scratch/k28-ab21-build-03/build.log`, return code
  `0`, `PEAK_JOB_BYTES=14722605056`, `ELAPSED_SECONDS=20.797`.
- Independent audit: `.scratch/k28-ab21-audit-01/audit.log`, return code `0`,
  `PEAK_JOB_BYTES=14706765824`, `ELAPSED_SECONDS=19.727`.
- The public theorem's raw `#print axioms` and `assert_axioms_only` both show
  only `[propext, Classical.choice, Quot.sound]`.
- Added `K28AB21ModTwoGenerationIff` to `lakefile.toml` after AB20.

## Cache and build boundary

The AB21 source was elaborated fresh; imports came from existing AB20/AB19/
AB18/AB17/AB16/AB15/AB14/AB13/AB12/AB11/AB10/AB6/AB5/AB4/AB3/AB2 replay
caches, historical literal-fresh/split caches, and the `.lake` base. This is
not a cold build. No B/E workspace was modified.

## Limits

- `hgen` remains an open hypothesis in this branch; this theorem only gives an
  equivalent group-theoretic formulation via the oddness of the actual range
  quotient.
- It does not prove `Nat.card Presented = 2^20`, odd-primary triviality,
  integral generation, or the ordinary class number.
- A5's AB9 terminal remains blocked on the real generated aggregate olean;
  A6's numerical determinant/global-index certificate remains open.
