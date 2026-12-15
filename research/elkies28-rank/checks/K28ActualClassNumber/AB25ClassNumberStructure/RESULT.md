# AB25: the class-number upper bound alone determines the ordinary class group

## Statement

For the actual ordinary class group
`OrdinaryClassGroup28 := Additive (ClassGroup (𝓞 K28Cubic.K))`, with no
row-relation (`hrows`), generation (`hgen`/`hpi`), presentation-cardinality
(`hcard`), or determinant hypothesis:

Under `hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20`:

1. `hiddenDim = 0`.
2. `ClassCount.twoRank OrdinaryClassGroup28 = 20`.
3. `ordinaryPiModTwo ordinaryPrime` is surjective.
4. `∀ x : OrdinaryClassGroup28, (2 : ℕ) • x = 0`.
5. `OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2)`.
6. `Nat.card OrdinaryClassGroup28 = 2 ^ 20`.

The same six conclusions hold under
`hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21`, because AB14 converts
the upper bound into the exact `2 ^ 20` class number using the proved
unconditional lower bound `2 ^ 20 ∣ classNumber`.

## Lean module

`proof/K28AB25ClassNumberStructure.lean`

Declarations under `classNumber = 2 ^ 20`:

- `hiddenDim_eq_zero_of_classNumber_eq_two_pow_twenty`
- `ordinary_twoRank_eq_twenty_of_classNumber_eq_two_pow_twenty`
- `ordinaryPiModTwo_surjective_of_classNumber_eq_two_pow_twenty`
- `ordinary_two_smul_eq_zero_of_classNumber_eq_two_pow_twenty`
- `ordinaryClassGroup_equiv_twoPow_of_classNumber_eq_two_pow_twenty`
- `ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_eq_two_pow_twenty`

Declarations under `classNumber < 2 ^ 21`:

- `hiddenDim_eq_zero_of_classNumber_lt_two_pow_succ`
- `ordinary_twoRank_eq_twenty_of_classNumber_lt_two_pow_succ`
- `ordinaryPiModTwo_surjective_of_classNumber_lt_two_pow_succ`
- `ordinary_two_smul_eq_zero_of_classNumber_lt_two_pow_succ`
- `ordinaryClassGroup_equiv_twoPow_of_classNumber_lt_two_pow_succ`
- `ordinaryClassGroup_card_eq_two_pow_twenty_of_classNumber_lt_two_pow_succ`

## Proof mechanism

`ClassCount.two_pow_twoRank_dvd_card` and
`K28AnalyticClassNumber.natCard_ordinaryClassGroup` show
`2 ^ twoRank ∣ 2 ^ 20`, hence `twoRank ≤ 20`.  The unconditional
joint-independence inequality `K28JointIndependence.twenty_add_hiddenDim_le_twoRank`
forces `hiddenDim = 0` and `twoRank = 20`.  Then
`K28HiddenDimension.hiddenDim_add_range_finrank` shows that the range of the
actual `ordinaryPiModTwo` has full `ZMod 2`-dimension `20`, equal to that of
`OrdinaryClassGroup28 ⧸ 2C`, so it is top and the map is surjective.

Let `T := (TwoRankQuotient.twoMap OrdinaryClassGroup28).range`.  The quotient
cardinality theorem
`TwoRankQuotient.card_quotient_range_eq_card_twoTorsion`, using
`ClassCount.card_twoTorsion_eq_pow` and `twoRank = 20`, gives
`|C ⧸ T| = 2 ^ 20`.  Since `|C| = 2 ^ 20`, the subgroup-cardinality identity
`AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup` forces `|T| = 1`,
so `T = ⊥` and every element of `C` is killed by two.  Finally
`K28OddPrimaryClosure.elementaryAddEquivOfCard` gives the additive
equivalence with `(Fin 20 → ZMod 2)`.

## Audit and build

- Fresh module build: `.scratch/k28-ab25-build-04/build.log`
  - `RETURN_CODE=0`, `PEAK_JOB_BYTES=14,721,699,840`,
    `ELAPSED_SECONDS=19.707`.
  - All twelve raw `#print axioms` and `assert_axioms_only` outputs report
    only `[propext, Classical.choice, Quot.sound]`.
- Independent audit: `Audit.lean` in this directory, compiled in
  `.scratch/k28-ab25-audit-01/audit.log`.
  - `RETURN_CODE=0`, `PEAK_JOB_BYTES=14,706,225,152`,
    `ELAPSED_SECONDS=18.744`.
  - all twelve declarations report only
    `[propext, Classical.choice, Quot.sound]`.

## Cache boundary

The AB25 source and its audit were elaborated fresh.  Imports were loaded
from existing AB2, AB3, AB4, AB5, AB13 and AB14 replay caches, the
historical `literal-fresh-20261211-021215-611` and
`four-assembly-20261211-014326-441` caches, and the `.lake` base.  This is
not a cold build.

## Open issues

The theorem is unconditional in the sense of requiring no row or generation
hypothesis, but it is conditional on the class-number upper bound
`NumberField.classNumber K28Cubic.K < 2 ^ 21` (or the exact value `2 ^ 20`).
The A5 terminal aggregate olean is still absent, and the A6 integer
global-index certificate and the numerical class-number bound remain open.
