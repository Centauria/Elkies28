# Final signature and axiom audit

The authoritative final audit is
[`proof/K28Audit/Rank28.lean`](../proof/K28Audit/Rank28.lean). It imports the
final theorem module and the `assert_axioms_only` elaborator, checks the exact
type of `rank_elkies28`, prints fully expanded signatures with `#print sig`,
prints axiom dependencies with `#print axioms`, and rejects any dependency
outside

```text
propext, Classical.choice, Quot.sound
```

The build fails if any audited declaration uses another axiom (including
`sorryAx`).

## Final theorem

[`proof/K28RouteEUnconditionalRank.lean`](../proof/K28RouteEUnconditionalRank.lean)
contains the global root declaration

```lean
theorem rank_elkies28 :
    Module.finrank ℤ
      EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28OrdinaryFinalConsumer.rank_elkies28_of_ordinaryModTwo_surjective
    Elkies28.RouteE.hgen_routeE_unconditional
```

The `#check` in the audit pins the same type. The curve is the original
`EllipticCurveRank.WeierstrassCurve.elkies28` from
[`proof/LowerBoundLocal.lean`](../proof/LowerBoundLocal.lean), not a
replacement structure, proxy point group, or changed target.

## Audited principal inputs

All names below are global declarations (the final consumer uses its own
namespace for the ordinary declarations).

```lean
Elkies28.K28OrdinaryFinalConsumer.ordinaryPiOn_0_133640 :
  OrdinaryPiOn 0 133640

Elkies28.K28OrdinaryFinalConsumer.ordinaryRows_all
    (i : Fin 149155) :
  ordinaryPi (FullData.A.row i) = 0

Elkies28.K28OrdinaryFinalConsumer.ordinaryRange_finrank_eq_twenty :
  Module.finrank (ZMod 2)
    (LinearMap.range (ordinaryPiModTwo ordinaryPrime)) = 20

Elkies28.RouteE.hgen_routeE_unconditional :
  Function.Surjective
    (K28OrdinarySemanticCompat.ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime)
```

The first two witness the complete non-scalar interval and the full set of
149,155 ordinary rows. The third is the ordinary mod-two image dimension
result (range dimension 20), not a claim about the full class number. The
fourth is the actual ordinary mod-two surjectivity theorem obtained from the
Route E analytic and coverage development.

## ERH is proved, not assumed

[`proof/RouteE/OAIERH.lean`](../proof/RouteE/OAIERH.lean) constructs Route E's
`EntireERHWitness` from the Lean theorem

```lean
OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
```

from the ported `proof/OAI/` development. That theorem is itself proved in
Lean; it is not an axiom, an `axiom` declaration, a parameter, or an
unverified external oracle. The final theorem's axiom report therefore does
not contain ERH, GRH, BSD, a class-number hypothesis, or any other mathematical
assumption beyond Lean's standard `propext`, `Classical.choice`, and
`Quot.sound`.

## Scope

This audit covers the unconditional rank-28 theorem and the principal inputs
listed above. The older
[`proof/K28Audit/All.lean`](../proof/K28Audit/All.lean) audits the historical
`dim W = 2` checkpoint and is not a substitute for this final audit.

The full ordinary class-number problem is not part of this release. In
particular, the result does not assert an exact ordinary class-group
presentation, its class number, an odd-primary index, or E's later full
integer-generation theorem. Those remain separate mathematical objectives.
