# Local squares at every finite place

## Verified theorem

`proof/K28QuadraticSplitting.lean` proves
`K28Backward.isSquare_loc_of_classCharacter_prime_trivial_unrestricted`.

For an ordinary quadratic class character κ with κ²=1, and a root α in its true
`classQuadraticH κ` satisfying α²=a and `K⟮α⟯=⊤`, the ordinary condition
`κ(v.classGroupMk)=1` implies

```lean
IsSquare (algebraMap K (New.LocField v) a.val)
```

for **every** finite place v. There is no odd-prime, tameness, positivity, or
local-square hypothesis. The root is genuine and the ordinary prime condition
is genuine; neither an S-unit representative nor local squareness is assumed.

## Mathematical argument

The ordinary Frobenius dictionary gives a uniformizer evaluation. Invertibility
of Frobenius can be removed by quadraticity. The proved ordinary unramifiedness
at the place kills every local unit, so the unit–uniformizer decomposition kills
the complete local Artin symbol. Hence the entire decomposition group lies in
the quadratic class character kernel. Complete splitting at a finite place above
v follows. Mathlib's finite-place Kummer/completion equivalence then produces
the local square root.

The final lead repairs select the intended `finitePlaceMulAction`, use the
inverse explicitly when relating `FinPlace.comap` with `finitePlaceEquiv`, and
transport the unit root through the inclusion of the true fixed field into the
ambient algebraic closure. These are interface fixes only, not changes to the
arithmetic target or its hypotheses.

## Independent validation

Lead direct replay with `lake env lean -j1` completed successfully in
26994.6041 ms, followed by the registered build in 31697.7393 ms.
Both produced the exact unrestricted theorem signature and the strict
`assert_axioms_only` result using only
`propext`, `Classical.choice`, and `Quot.sound`.

Validated production SHA-256:
`63C21AC5BF2FD2D487DC1B219C575B925B53DD929153BC1B1365E561204685BD`.
The registered build ended `Build completed successfully (29591 jobs)`, where
that count includes cached dependency replay, not new arithmetic assertions.
The local replay and registered transcripts are retained here for diagnostics;
they are not included in the source/docs Git commit.

The producer's two earlier whole-file attempts failed. Those failed assertions
and incomplete OLEans are not treated as verification. No run after the lead's
successful full-file replay has changed the production source hash.

## Scope

This completes an arbitrary-finite-place Kummer localization using ordinary
CFT. It does not supply ordinary modulo-square generation, an S-unit root, a
principal correction half-ideal, zero localized evaluation kernel, complete
certified-row relations, or the original Elkies rank=28 endpoint. The next task
is to specialize the generic bridge to genuine small and retained primes and
continue the global supported-square-class/generation investigation.
