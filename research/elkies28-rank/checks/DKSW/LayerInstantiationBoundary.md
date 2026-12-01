# Coordinator status: unaccepted literal-layer direction

`smx4q9ome/m2` ended without a submitted solution. The coordinator independently
replayed the four general declarations in `ActionIdentity.lean`; their output
is in `ActionIdentity.replay.log` and contains only standard axioms, plus three
unused-number-field-instance linter warnings. The literal
`DyadicLayerInstantiation.lean` remains only in the member's workspace, with no
`.olean`; this is not a compiled dyadic `hT` result and is not retained as a
checked theorem below.

The member's boundary record follows.

# Direction A: literal dyadic instantiation — checked core and explicit blocker

## Status

**The literal dyadic adapter is not compiled.**  This is not a completed
instantiation of `SmoothUnitQuotient`, and it is not progress toward closing
ERH, Elkies28, or DKSW's main theorem.  The verified part is the action
identity needed by that adapter; the source-facing adapter is retained without
an `.olean` so it cannot be mistaken for a checked theorem.

## Checked in Lean 4.33.1

`ActionIdentity.lean` proves, for an algebra automorphism and a finite-place
action satisfying the native ideal compatibility equation,

- `primeAct_ringEquiv_eq_smul`;
- `primeAct_ringEquiv_inv_eq_smul`;
- `primeAct_algEquiv_eq_smul`;
- `stablePrimes_of_galois_smul`, which turns stability under the Galois place
  action into the exact source `StablePrimes` class used by divisor and
  fractional-ideal actions.

The compatibility equation is
`(σ • w).asIdeal = σ • w.asIdeal`.  The source
`GroundTheory.Global.SemiLocal` instance proves it by `rfl`, as its
`smul_asIdeal` declaration shows.  No alternative native field or layer type is
introduced here.

`rebuild_small.sh` serially rebuilds the actual New `SelmerModule`,
`SelmerAction`, the retained `SmoothUnitQuotient`, and this identity file.
`rebuild_verified.log` records `SMALL_REBUILD_OK`, Lean 4.33.1, and nonempty
OLEANS.  All four new exports and all three smooth-unit exports have precisely
`[propext, Classical.choice, Quot.sound]` in their `#print axioms` output.
There is no `sorry`, `admit`, new `axiom`, `native_decide`, `opaque`, or
`unsafe` declaration in the submitted source.

## Literal source adapter, not yet verified

`DyadicLayerInstantiation.lean` uses exactly

- `T = layerPlacesAbove 2 E b q`;
- `layerConjugation 2 E b` and its underlying ring automorphism;
- the explicit `layerBaseAlgebra` instance and
  `IsScalarTower.of_algebraMap_eq (fun _ => rfl)`;
- `primeAct_ringEquiv_inv_eq_smul ... (fun _ _ => rfl)`;
- `layerSmoothing_stable (E := E) b q`.

It states the exact inverse-`primeAct` premise, the conjugation smooth-unit
quotient, the valued `w.valuation H (... - 1) < 1` congruence at every `w ∈ T`,
and full-group `StablePrimes` for `RibetLayerGroup 2 E b`.  It does not replace
these by a generic smooth-unit curve or an arbitrary field.

The direct attempt fails before elaboration, at the absent
`New.Congruences.FirstOrder.RibetLayerMinus.olean`; see
`build/DyadicLayerInstantiation.attempt.log`.  Thus none of those literal
statements is asserted here as checked.

## Exact build boundary

The required two real layer imports have a 467-module, 278,543-line internal
source closure.  The source checkout is `c578e9b1...` and declares Lean 4.36.0;
this task permits only the installed Lean 4.33.1 small builds and forbids the
whole Axiom 4.36 build and toolchain installation.  A small attempt to import
the finite-place Galois action failed in the unrelated source proof
`ContinuousCompletionMap.lean:88`: the active Mathlib supplies
`ramificationIdx' w.asIdeal`, while the 4.36 source expects
`w.asIdeal.ramificationIdx (𝓞 K)`.  No upstream source was patched and the
large build was not launched.  See `DEPENDENCY_AUDIT.txt` and the full failing
module log.

Consequently the unresolved step is **elaboration of the literal adapter
against a compatible compiled layer environment**, not a demonstrated
mathematical inconsistency: source `layerSmoothing_stable` has exactly the
needed closure after the checked action identity.  Supplying the old generic
base-prime theorem again would not discharge this step.
