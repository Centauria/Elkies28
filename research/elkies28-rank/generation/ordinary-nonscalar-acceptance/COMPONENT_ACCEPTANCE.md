# Locally compiled A-axis components

All commands in this workspace use the locked toolchain through
`lake env lean`.  The large generated tree is compiled separately with
`incremental_build.py`; the modules below were compiled directly because
their local dependency closure was built the same way.

## Build command

The direct command pattern was

```
lake env lean -M 16384 -j1 -o .lake\build\lib\lean\<Module>.olean -i .lake\build\lib\lean\<Module>.ilean proof\<Module>.lean
```

`K28HiddenCharacterBasis` used `-M 8192`; `K28AB1Final` and the downstream
modules used `-M 16384`.  The corresponding logs are local, untracked files
under `research/elkies28-rank/generation/ab1-acceptance/`.

## `K28AB1Final`

Signatures:

```lean
Elkies28.K28AB1Final.ordinary_range_finrank_eq_twenty_of_raw_relations
    (hrows : ∀ i : Fin 149155,
      Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Module.finrank (ZMod 2)
      (LinearMap.range (ordinaryPiModTwo ordinaryPrime)) = 20

Elkies28.K28AB1Final.ordinary_twoRank_eq_twenty_of_raw_relations_and_surjective
    (hrows : ∀ i : Fin 149155,
      Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective K28OrdinaryPresentation.ordinaryPi) :
    ClassCount.twoRank K28OrdinarySemanticCompat.OrdinaryClassGroup = 20
```

Both report only `[propext, Classical.choice, Quot.sound]`; see
`K28AB1Final.log`.

## `K28AB3ModTwoExact`

The local copy compiles with `-M 16384`.  Its six declarations all report only
the three standard axioms; see `K28AB3ModTwoExact.log`:

- `fullDataModTwoRelations_le_ker_of_raw_relations`
- `ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations`
- `ordinary_modTwo_kernel_finrank_eq_92618_of_raw_relations`
- `fullDataModTwoRelations_finrank_ge_92618`
- `fullDataModTwoRelations_eq_ker_of_raw_relations`
- `modTwoQuotientEquivRange_of_raw_relations`

The two key signatures are

```lean
(hrows : ∀ i : Fin 149155,
  Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) →
  Elkies28.K28OrdinarySemanticCompat.fullDataModTwoRelations =
    (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime).ker

(hrows : ∀ i : Fin 149155,
  Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) →
  ((Fin 92638 → ZMod 2) ⧸ fullDataModTwoRelations) ≃ₗ[ZMod 2]
    (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime).range
```

## `K28OrdinaryRangeTwenty`

This wrapper consumes the actual aggregate interface:

```lean
Elkies28.K28OrdinaryRangeTwenty.ordinaryRange_finrank_eq_twenty_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) :
    Module.finrank (ZMod 2)
      (LinearMap.range
        (Elkies28.K28OrdinarySemanticCompat.ordinaryPiModTwo
          Elkies28.K28OrdinaryPresentation.ordinaryPrime)) = 20

Elkies28.K28OrdinaryRangeTwenty.ordinaryTwoRank_eq_twenty_of_aggregate_and_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hpi : Function.Surjective
      Elkies28.K28OrdinaryPresentation.ordinaryPi) :
    ClassCount.twoRank
      Elkies28.K28OrdinarySemanticCompat.OrdinaryClassGroup = 20
```

Both report only the standard three axioms; see
`K28OrdinaryRangeTwenty.log`.

## `K28OrdinaryAggregateBridge`

This tracked bridge module has three declarations, all audited with only the
standard three axioms; see `K28OrdinaryAggregateBridge.log`:

```lean
ordinaryRows_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (i : Fin 149155) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0

rank_elkies28_le_twenty_eight_add_evaluationKernel_of_aggregate
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point ≤
      28 + Module.finrank (ZMod 2)
        (Elkies28.K28LocalizedMod2Characters.characterEvaluation.ker)

rank_elkies28_of_aggregate_and_ordinaryModTwo_surjective
    (hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)
    (hgen : Function.Surjective (ordinaryPiModTwo ordinaryPrime)) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28
```

## Final status

The input was discharged by the completed local NonScalar build and the final
consumer.  `K28OrdinaryFinalConsumer.ordinaryRows_all` now covers all 149155
rows, and `proof/K28RouteEUnconditionalRank.lean` proves the original
rank-28 theorem using E's `RouteE.hgen_routeE_unconditional`.  The terminal
audit is in `final-rank-audit.log`.  See `FINAL_ACCEPTANCE.md` and
`DELIVERY_MANIFEST.md` for the clean commit series, commands and provenance.
