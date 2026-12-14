# AB13: class number `2^20` implies integral generation under `hgen`

## Exact statement

The module `proof/K28AB13ClassNumberGeneration.lean` proves:

```lean
theorem ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime))
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi
```

No `hcard`, `hpi`, determinant, or global-index hypothesis is used.

## Mechanism

AB5 gives that the ordinary two-primary component has cardinality `2^20` and
that the actual two-primary map is surjective under `hrows` and `hgen`.  If the
whole class number is `2^20`, that subgroup has the same cardinality as the
whole class group, hence is top.  A class in the top two-primary component is
then hit by a two-primary presented element; lifting its quotient class to a
coordinate vector produces a literal preimage under `ordinaryPi`.

## Verification

- Fresh source elaboration: `.scratch/k28-ab13-build-01`, return code 0, peak
  job bytes `14,712,377,344`, elapsed `28.488 s`.
- Independent audit:
  `research/elkies28-rank/checks/K28ActualClassNumber/AB13ClassNumberGeneration/Audit.lean`.
- Raw `#print axioms` and `assert_axioms_only` show only `propext`,
  `Classical.choice`, `Quot.sound`.

## Cache boundary

The AB13 source was elaborated fresh; imports came from the AB5/AB4/AB3/AB2
replay caches, the historical literal-fresh cache, the four-assembly split
cache, and the base `.lake` build.  This is not a cold build.

## Impact

Together with the unconditional divisibility
`2^20 ∣ NumberField.classNumber K28Cubic.K` from
`K28ActualTwoTorsionShort.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber`,
any proof of an upper bound `classNumber < 2^21` would immediately produce
`classNumber = 2^20` and, under `hrows` and `hgen`, integral generation `hpi`.
The present file does not assert that upper bound or the numeric class number.
