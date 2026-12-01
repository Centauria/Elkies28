# Normalized analytic and quotient assembly

## Result

`QuotientCharacterSum.lean` proves two dictionary facts on actual
`RibetLayerQuotient`/`RibetLayerGroup` objects:

* `scaled_raw_character_sum` reindexes the forward raw coefficient sum and
  divides it by an integer under the integral relation $N\vartheta=\theta$;
* `refined_label_reading_of_raw` applies the genuinely built
  `dyadic_theta_all_complex_readings`, turning that relation into the
  $N^{-1}L$ input required by `RefinedUnitPower`.

`EndpointNormalizedAssembly.lean` then proves
`DKSW.LiteralAssembly.exists_unit_of_h10_normalized_coefficients`.
Given an actual ideal equation (10), its honest divisor identity, the
integral coefficient law for $N=2^{n-2}$, actual Dirichlet/smoothing data,
and the trivial-stabilizer condition, it returns a unit of the layer with all
four literal conclusions:

1. valuation one at every finite place with different real-base prime from
   that of the selected $P$;
2. norm one under every complex embedding;
3. the unscaled inverse-orbit reading against `layerEulerReading` on the
   actual profinite quotient;
4. the congruence $v(u-1)<1$ at every place below the smoothing prime.

The target reading is derived through `layerQuotientEquiv` and
`layerLabelEquiv_layerQuotientRestriction`. Its character is the rational
angle of the pullback character, not a freely inserted second L-function.
The same integer is used for normalized coefficients and the final power.
There is no desired-unit, `DKSWDyadicUnits`, hfit, or h9 assumption.

## Scope and remaining arithmetic

This is a **conditional fixed-prime assembly**, not a proof of the universally
quantified `DKSWDyadicUnits`. The supplied ideal/divisor equation and
normalized coefficient relation are genuine obligations; packaging them with
another name would not have been progress. These are now the precise inputs
that the global normalized Fitting/class-module work must provide, together
with the underlying full-dual Strong Brumer–Stark membership accepted only as
an explicit premise by `../AwayTwo/`. The raw split/saturated component in
`../DirectAnnihilation/` does not supply these normalized general inputs.

The $n\geq2$ condition entering the final power is still obtained genuinely
by `HasUnitSubStar`, not silently assumed. The separate general classical
Jacobi theorem is not proved by this component.

## Verification

Both new files were compiled in the pinned Lean 4.36 environment after first
rebuilding the tracked `RefinedUnitPower` and
`EndpointFromPrincipalCorrection` sources from identical bytes. The checked
upstream objects are the accepted local unit, orbit, semantic and library
files recorded elsewhere in this DKSW index. `QuotientCharacterSum.log`
contains two standard-axiom rows and `EndpointNormalizedAssembly.log` one;
each list contains only `propext`, `Classical.choice`, and `Quot.sound`.
`NormalizedAssemblySources.sha256` records the new inputs. An erroneous
intermediate direction mismatch was discarded: the final character is
pulled back through `layerQuotientEquiv.symm`, with explicit composition and
sum reindexing. No error-containing artifact is retained as a receipt here.
