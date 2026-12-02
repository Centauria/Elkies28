# General-E Jacobi-layer units with exact selected-place orders

## Outcome

This direction proves new local arithmetic for the **actual**
`New.OddPart.jacobiLayerUnit` in `layerField ℓ E b`.  It does not define a
replacement unit or a model place.  The principal remaining boundary of the
accepted `ClassicalJacobiLayer` component was that it had archimedean norm one
and valuation one away from `p`, but no normalized order formula above `p` on
this general-E layer.  The new results below supply that formula under explicit
rational degree-one splitting hypotheses.

All declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

### 1. Complete prime-orbit order transport on the actual layer

`New.OddPart.neg_log_valuation_jacobiLayerUnit_of_degree_one`
(`src/JacobiLayerSelectedValuation.lean`) proves, for an actual Jacobi family
and `M = ℓ ^ b`, the following.  If `A` lies over the rational place `p` and
over `w : FinPlace (layerField ℓ E b)`, and

```lean
w.asIdeal.ramificationIdx (𝓞 ℚ) = 1
w.asIdeal.inertiaDeg (𝓞 ℚ) = 1
```

then there is an explicit natural number `a` with

```lean
-((w.valuation (layerField ℓ E b)
  (jacobiLayerUnit E b hJ hx : layerField ℓ E b)).log : ℤ) =
  floorDiff c (a • x).
```

The proof forms the rational fixing subgroup `U` of the layer.  The two indices
being one puts `decompGroup Gal(Ω/ℚ) A` in `U`, and
`IsPlaceOver.ramification_in_tower` gives
`ordRat (layerField ℓ E b) A = ordRat ℚ A`.  It then applies the genuine
`ordRat_ofBase` identity to the layer unit and the already accepted complete
Jacobi-orbit formula `exists_cyclotomicChar_ordRat_jacobi_eq`.  Thus this is a
transport of the normalized integer order on the same field unit, not an
ambient valuation equation mistaken for the `FinPlace` order.

At the base place, the sharper theorem
`New.OddPart.neg_log_valuation_jacobiLayerUnit_at_base` has no undetermined
orbit multiplier.  It uses `hJ.ordRat_eq hx` directly and concludes

```lean
-((w.valuation (layerField ℓ E b)
  (jacobiLayerUnit E b hJ hx : layerField ℓ E b)).log : ℤ) =
  floorDiff c x.
```

### 2. Degree-one splitting proves the modulus congruence

`New.OddPart.modEq_one_of_layer_degree_one`
(`src/JacobiLayerDegreeOne.lean`) proves, under the same `e = f = 1` hypotheses
and `A.valuation ((ℓ ^ b : ℕ) : Ω) = 1`, that

```lean
p ≡ 1 [MOD ℓ ^ b].
```

Every `ℓ^b`-th root of unity belongs to the literal layer: an element of
`layerKer ℓ E b` has cyclotomic character one over `E`, hence also after
restriction of scalars to `ℚ`.  The decomposition inclusion therefore makes a
Frobenius element fix all these roots.  The cyclotomic character is one on the
`ℓ^b`-torsion; `IsFrob.mem_ker_cyclotomicCharMod_iff` converts this to the
stated congruence.  The `M = 1` exponent edge case is included.

### 3. Actual unit existence, not merely a formula with a family hypothesis

The library's `exists_isJacobiFamily` constructs the Gauss-sum/Jacobi family.
The theorem
`New.OddPart.exists_jacobiLayerUnit_of_layer_degree_one` derives the modulus
congruence as above and returns a genuine `u : (layerField ℓ E b)ˣ` satisfying

* `‖φ u‖ = 1` for every complex ring embedding `φ`;
* `v.valuation _ u = 1` at every layer place carried by an
  `IsPlaceOver C v` witness with `C.valuation p = 1`;
* an explicit `a` giving the new selected-place order formula.

The companion
`New.OddPart.exists_jacobiLayerUnit_norm_valuation_and_base_order`
keeps the modulus congruence as a premise but gives the exact anchored order
`floorDiff c x`, rather than an unspecified conjugate coefficient.  The earlier
form `exists_jacobiLayerUnit_norm_valuation_and_degree_one_orders` is retained
as the non-anchored producer.  None of these theorems takes
`IsJacobiFamily` as a top-level input; it is constructed internally.

### 4. Checked level-eight nonzero specialization

`src/JacobiCoefficientControl.lean` proves without `native_decide`

```lean
(8 : ℕ) • QZ.mk (1 / 8 : ℚ) = 0
floorDiff 2 (QZ.mk (1 / 8 : ℚ)) = -1.
```

Consequently `New.OddPart.exists_jacobiLayerUnit_levelEight_order_neg_one`
produces, under `p ≡ 1 [MOD 2^3]`, the displayed base-place and degree-one
hypotheses, an actual unit of `layerField 2 E 3` with all complex norms one,
valuation one away from `p`, and **selected normalized order exactly `-1`**.
The negative order is a proved conclusion about that unit at `w`, not just a
nonzero abstract coefficient control.

## Exact scope and non-claims

This is a bounded general-E Jacobi-layer valuation/unit component toward the
local part of DKSW.  The splitting assumptions are rational degree-one
assumptions over `ℚ`, and are not derived here from DKSW's relative trivial
stabilizer assumption.  The away-from-`p` clause is the actual
`IsPlaceOver` local statement, not yet a reformulation using every relative
`w.below F ≠ p`.

No all-character valuation sum, `layerEulerReading`, Artin/Dirichlet special
value comparison, final `T`-smoothing congruence, covariant Fitting member,
`hfit`, `h₂`, `haw`, full-dual statement, `ConeArithmetic`, or
`ERHLiteratureInputs.DKSWDyadicUnits` proof is claimed.  R46 is not reused as a
smoothing or unit theorem.  This also does not generalize to ramified or positive
inertia-degree places without an additional ramification correction.

## Sources and replay

The two accepted modules in `src/` are byte-identical (checked by `cmp`) to

* `research/elkies28-rank/checks/DKSW/ClassicalJacobi/ClassicalJacobiOrbit.lean`;
* `research/elkies28-rank/checks/DKSW/ClassicalJacobi/ClassicalJacobiLayer.lean`.

They were rebuilt, not counted as new results.  The new implementation modules
are `JacobiLayerSelectedValuation.lean`, `JacobiLayerDegreeOne.lean`, and
`JacobiCoefficientControl.lean`.  `Inspect.lean` records the expanded main
signatures.

Run `./replay.sh` in this directory.  The final run deleted and rebuilt every
module's `.olean` in dependency order.  It used Lean 4.36.0, checked the exact
Mathlib and DedekindZeta revisions in the task, obtained `LEAN_PATH` from
`.scratch/dk-sw-layer-36/source`, used `-R` on the root containing each input
source, and serialized every Lean process with the shared `compile.lock`.  The
pinned upstream compiled library was reused; no accepted DKSW result cache was
used as a substitute for rebuilding these two Jacobi prerequisites.

`logs/Replay.log` is the complete clean replay log, including expanded
signatures and all 23 axiom reports (with inspection repetitions).
`logs/FinalReplay.stdout.log` is the captured successful driver output.  Every
axiom list is a subset of `{propext, Classical.choice, Quot.sound}`.  The audit
rejects `sorry`, `admit`, custom `axiom`, `native_decide`, `opaque`, `unsafe`,
errors, and `sorryAx`.  The final line is

```text
M3_REPLAY_OK: 23 standard-only axiom reports; actual general-E Jacobi-layer unit orders and degree-one modulus arithmetic.
```

`Sources.sha256` records the source and replay-script hashes.  Only style
linter warnings for proof-valued `letI` declarations and an inherited unused
section-variable warning remain; there are no compilation errors.
