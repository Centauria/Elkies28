# Scalar norm-image injection and its 13-dimensional base

**Status: independently rebuilt and accepted algebraic component. It reduces
him≥13 to the actual bad-prime cardinality 12. No cardinality, unit-space 29,
localized class bound or unconditional rank result follows.**

## Actual scalar/unit map

`formal/ScalarNormImage.lean` constructs `scalarSUnitMap` from units at literal
`e28Normal.badPrimes` to units at literal `FactorPrimesAbove`.  No set-cardinality
argument is used: `under_notMem_of_notMem_primesAbove` identifies the base place,
and `valuation_algebraMap_eq` proves mapped-unit membership.  Its
`scalarSquareClassMap` descends to quotient square classes, with square
representatives mapped to squares as required.

For the unique cubic factor, `finrank_factorField=3`, so
`Algebra.norm ℚ (algebraMap ℚ FactorField c) = c^3`.  On S-unit square classes
the actual map satisfies

```
unitNormClass (factorNormMap ...) ExtensionPrimes ∘ scalarSquareClassMap =
  baseUnitSquareToModPow.
```

The proof explicitly chooses `u⁻¹` as square witness and verifies
`c^3*(u⁻¹)^2=c`.  The right-hand base map is the established injection of
S-unit square classes into the closed square-class group.  Consequently
`baseUnitToNormRange` is genuinely injective, not just an assignment claimed
to hit a range without proof.  Its additive form gives
`finrank base ≤ dimUnitNormRange`.

## Exact 13-dimensional computation

`finrank_baseUnitSquare` is a real S-unit calculation, not merely `12+1`:

* exact `BasePrimes.ncard=12`, explicitly an argument;
* `finrank_sUnit_of_numberField` gives S-unit rank as base rank plus #S;
* `NumberField.Units.rank ℚ = 0`;
* rational S-unit 2-torsion exactly `{1,-1}`: -1 is constructed, nonzero,
  square-trivial, and combined with the prior general `≤2` bound;
* the finite S-unit quotient-of-squares/ModN cardinality formula.

Hence base unit square-class finrank is 12+1=13, and the injection gives
`13≤dimUnitNormRange` for the actual factor norm map.

`formal/ScalarNormConsumer.lean` applies this directly to the repaired
`NormUnitLocalized` theorem.  It retains hU:29, hcard:base ncard=12 and hg≤12
on exactly `FactorPrimesAbove...integer`.  With all three it conditionally
proves finrank 28.  hU and hg are still separate missing numerical facts,
not lemmas proved by this file.

## Verification

Both files compiled serially: image 5.82 s, consumer 2.37 s.  All nine image
and two consumer axiom lists contain only `propext`, `Classical.choice`, and
`Quot.sound`.  Source hashes match the donor, and current build logs plus
original Build.log/SHA256SUMS are retained here.

The 26 upstairs places are not needed for him, though they remain relevant to
hU=29.  Literal base ncard=12, factor/ring/class-data transport, GRH generation
and hg≤12 remain separate open obligations.  Nothing here rebrands a generic
S-unit closed model as canonical Sel₂(E).
