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

## Verification

- Fresh source elaboration: `.scratch/k28-ab15-build-02`, return code 0,
  peak job bytes `15,368,351,744`, elapsed `44.561 s`.
- Independent audit:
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
