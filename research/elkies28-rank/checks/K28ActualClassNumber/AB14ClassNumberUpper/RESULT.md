# AB14: a class-number upper bound below `2^21` closes the endpoint

## Exact statements

The module `proof/K28AB14ClassNumberUpper.lean` proves:

```lean
theorem ordinary_classNumber_eq_two_pow_twenty_of_lt_two_pow_succ
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    NumberField.classNumber K28Cubic.K = 2 ^ 20

theorem ordinaryPi_surjective_of_raw_relations_and_modTwo_surjective_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime))
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi
```

The first statement uses only the unconditional lower bound
`2^20 ∣ NumberField.classNumber K28Cubic.K` from
`K28ActualTwoTorsionShort.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber`;
the second then applies AB13.

## Mechanism

Write `h = 2^20 * m`. If `h < 2^21`, then `m > 0` and `m < 2`; hence `m = 1`
and `h = 2^20`. AB13 converts `classNumber = 2^20` and `hgen` into surjectivity
of the actual integral `ordinaryPi`.

## Verification

- Fresh source elaboration: `.scratch/k28-ab14-build-01`, return code 0, peak
  job bytes `14,709,387,264`, elapsed `21.346 s`.
- Independent audit:
  `research/elkies28-rank/checks/K28ActualClassNumber/AB14ClassNumberUpper/Audit.lean`.
- Raw `#print axioms` and `assert_axioms_only` show only `propext`,
  `Classical.choice`, `Quot.sound`.

## Cache boundary

The AB14 source was elaborated fresh; imports came from the AB13 build, the
AB5/AB4/AB3/AB2 replay caches, the historical literal-fresh cache, the
four-assembly split cache, and the base `.lake` build. This is not a cold
build.

## Impact and limits

AB14 reduces the remaining analytic/A7 endpoint to an upper bound
`classNumber K28Cubic.K < 2^21` (together with `hrows` and `hgen`). It does
not prove that bound, does not prove `hgen`, and does not resolve A5 or A6.
The unconditional ordinary class number and integral generation remain open.
