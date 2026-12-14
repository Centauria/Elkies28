# K28 AB1 retained/hidden rank component

This component proves the A+B joint retained-image step on the actual K28 objects.
It is deliberately separate from the original exact-class-number task.

## Actual objects

- `OrdinaryClassGroup` is `Additive (ClassGroup (𝓞 K28Cubic.K))`.
- `ordinaryPiModTwo ordinaryPrime` is the existing mod-two map on all 92,638
  retained columns, not a replacement factor base.
- `hiddenCharacters` are additive quadratic class characters vanishing on every
  one of those ordinary classes. `hiddenDim` is its finite `F₂`-dimension.
- The 22 short units and their actual fractional-ideal square roots come from
  `K28ActualTwoTorsionShort`; the 22 retained local residue certificates come
  from `K28RetainedQuadratic`.

## Constructed arithmetic and proofs

1. `K28ResidueLocalBridge` identifies the genuine completion residue field with
   the `ZMod p` residue map, so local square certificates have the same prime
   and carrier as the retained matrix.
2. `K28HiddenKummerData` chooses a genuine Kummer radicand for every hidden
   character, with total positivity, retained local-square proofs, the
   Kummer/Artin Galois equality, and a real fractional-ideal square root `J`.
   The zero character has the explicit `a=1, J=1` branch.
3. `K28HiddenProduct` proves that a square binary product of hidden basis
   radicands has zero coefficient vector. Total positivity excludes the
   negative-square alternative.
4. `K28JointIndependence` combines the retained local left inverse with the
   hidden Kummer independence. Its actual theorem is
   `20 + hiddenDim ≤ ClassCount.twoRank OrdinaryClassGroup28`.
5. `K28HiddenDimension` identifies hidden characters with the dual annihilator
   of `range ordinaryPiModTwo`, yielding
   `hiddenDim + finrank(range ordinaryPiModTwo) = twoRank`.
6. `K28AB1Final` therefore proves, with all actual integral rows only,
   `finrank(range ordinaryPiModTwo) = 20`. With the existing integral `hpi`
   premise as well, it proves `twoRank = 20` for the genuine class group.
7. `K28JointIdealDimension` independently records the unconditional divisor
   `2^(20 + hiddenDim) ∣ NumberField.classNumber K28Cubic.K` and its non-strict
   lower-bound consequence. A strict `<` version requires an explicit strict
   rank-gap premise; no unconditional strict claim is made.

## Replay

From the repository root, using native unoptimized Python 3.12:

```text
python research/elkies28-rank/checks/K28ActualClassNumber/AB1Rank/replay.py \
  --out .scratch/k28-ab1-rank-replay
```

The entry creates a new private output directory, builds the actual consumer,
elaborates every new source directly, and runs a separate audit containing
`#print sig`, raw `#print axioms`, and `assert_axioms_only` for all public
 declarations. Only `{propext, Classical.choice, Quot.sound}` are accepted.
There is no `native_decide`, `sorry`, `admit`, custom axiom, `opaque`, `unsafe`,
or `implemented_by` in this component. Logs and receipts are private and are
not source inputs.

## Boundary

The first AB1 rank theorem still has the explicit `hrows` premise. The second
has exactly the existing `hrows` and `hpi` premises. Neither theorem supplies
those producers, proves ordinary exactness, computes the exact ordinary class
number, or supplies the numerical global-index/complete odd-primary
certificate. Those remain NOT YET items of the parent task.
