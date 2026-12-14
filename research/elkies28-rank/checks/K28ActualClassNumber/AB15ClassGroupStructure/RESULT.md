# AB15: class group structure from the class number alone

## Exact statements

The module `proof/K28AB15ClassGroupStructure.lean` proves:

```lean
theorem ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Nat.card OrdinaryClassGroup28 = 2 ^ 20

noncomputable def ordinaryClassGroup_equiv_twoPow_of_raw_relations_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2)

noncomputable def ordinaryClassGroup_equiv_twoPow_of_raw_relations_modTwo_surjective_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hgen : Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime))
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2)

noncomputable def ordinaryClassGroup_equiv_twoPow_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2)

theorem ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Nat.card OrdinaryClassGroup28 = 2 ^ 20

theorem twoPrimaryToOrdinary_surjective_of_raw_relations_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Function.Surjective (K28AB4TwoPrimarySplit.twoPrimaryToOrdinary hrows)

theorem ordinaryPiModTwo_surjective_of_raw_relations_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)

theorem ordinaryPi_surjective_of_raw_relations_classNumber
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hclass : NumberField.classNumber K28Cubic.K = 2 ^ 20) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi

theorem ordinaryPiModTwo_surjective_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective
      (K28OrdinarySemanticCompat.ordinaryPiModTwo
        K28OrdinaryPresentation.ordinaryPrime)

theorem ordinaryPi_surjective_of_raw_relations_lt_two_pow_succ
    (hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hlt : NumberField.classNumber K28Cubic.K < 2 ^ 21) :
    Function.Surjective K28OrdinaryPresentation.ordinaryPi
```

## Mechanism

AB4 gives the actual additive split
`OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) × D`.  The known class number
`2^20` and the already-proved cardinality `2^20` of the first factor force
`Nat.card D = 1`, hence `D` is trivial.  Equivalently, the composite of the
literal equivalence `Presented_(2) ≃+ (Fin 20 → ZMod 2)` with the injective
actual map `twoPrimaryToOrdinary` is an injective additive map between
finite groups of the same cardinality `2^20`, hence bijective.  The final
theorem combines this with AB14.

Once the class number is `2^20`, the same injection is surjective because
`Presented_(2)` and `OrdinaryClassGroup28` both have cardinality `2^20`; its
reduction modulo two is therefore surjective.  AB4 identifies the range of
this reduced map with the range of `ordinaryPiModTwo`, giving mod-two
generation without assuming `hgen`.  AB13 then yields surjectivity of the
actual `ordinaryPi`.  Combined with AB14, the single bound
`classNumber < 2^21` suffices under `hrows`.

## Verification

- Fresh source elaboration: `.scratch/k28-ab15-build-04`, return code 0,
  peak job bytes `15,373,983,744`, elapsed `55.410 s`.
- Independent audit: `.scratch/k28-ab15-audit-03`, return code 0, peak job
  bytes `14,706,176,000`, elapsed `23.262 s`, using
  `research/elkies28-rank/checks/K28ActualClassNumber/AB15ClassGroupStructure/Audit.lean`.
- Raw `#print axioms` and `assert_axioms_only` show only `propext`,
  `Classical.choice`, `Quot.sound`.

## Cache boundary

The AB15 source was elaborated fresh; imports came from the AB14/AB13/AB10/
AB6/AB5/AB4/AB3/AB2 replay caches, the historical literal-fresh and
four-assembly split caches, and the base `.lake` build.  This is not a cold
build.

## Impact and limits

AB15 removes `hcard` and `hpi` from the conditional class-group structure
statement once the class number is known.  It does not prove the class
number, `hgen`, or the upper bound in AB14; A6 and the unconditional ordinary
class number remain open.

The `..._lt_two_pow_succ` corollaries remove the unused `hgen` hypothesis from
the class-number-upper-bound route by applying AB14 directly.  The original
`..._modTwo_surjective_lt_two_pow_succ` declaration is retained for
compatibility even though its `hgen` argument is not needed.

The class-number results also show that `hgen` is not an independent premise
once the class number is `2^20`: the mod-two generation theorem is derived
from the actual two-primary cardinalities and AB4's range identity.  This
does not remove the need for an upper-bound certificate or for A6's odd-part
certificate.
