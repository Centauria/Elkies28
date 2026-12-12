# B0/B1 recovery: verified local mathematical closure

State on 2026-12-12: the unconditional rank upper bound is **not** yet proved. This note records the actual arithmetic reduction, not an assumption-free class-group calculation.

## New checked theorem chain

* `proof/K28RealKummerKill.lean` proves zero rational 2-torsion and that the F2-dimension of the actual Kummer image is the integer Mordell--Weil rank. It is adapted from historical proofs, but no upstream rank theorem containing `sorry` is used.
* `proof/K28RealSignClosure.lean:467-533` constructs a nonzero real pair-sign functional on the **actual norm Kummer image**, using the signs of the normalized derivative at the middle and largest real roots. `pairSignFunctional_normMu` has a pointwise proof for every rational point. Its finite-point branch is `μ_X = x - root`; no finite prime valuation is being presented as a real sign.
* `Elkies28.PrimeAbove26.ncard_primesAbove_eq_26` is supplied by the existing 12 bad-rational-prime certificates. The prior conditional fibre-cardinality sum is no longer a premise of the endpoint.
* `Elkies28.RealSignClosure.twenty_nine_le_dimNormSel` and `thirteen_le_localized_class` are unconditional. Hence `dimNormSel ≤ 28` would contradict them; the proper endpoint is the 29-dimensional ambient bound with the nonzero functional killing the rank image.
* `Elkies28.K28LocalizedRankEndpoint.rank_of_localized` has literal input `classTorsionRank2 (fullPlaces.integer FactorField) ≤ 13` and output exactly `Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28`, using `OMA.solution` for the lower bound. A direct single-file Lean pass on the alias shows standard `propext`, `Classical.choice`, `Quot.sound` only.
* `proof/K28LocalizedSmallEndpoint.lean` combines this with the checked `K28LocalizedDimensionBridge`: the single arithmetic hypothesis is `classTorsionRank2 (smallPlaces.integer FactorField) ≤ 15`. Its strict `assert_axioms_only` checks are in the source; the final build log is `research/elkies28-rank/generation/routeB-build.stdout.log`.

## Scope

There is no new ordinary-class-group presentation, factor-base surjectivity, or `hrows` assumption hidden in the B0/B1 aliases. The class-group upper bound remains an actual open arithmetic input, not a symbolic `Fact` or a driver exit code.
