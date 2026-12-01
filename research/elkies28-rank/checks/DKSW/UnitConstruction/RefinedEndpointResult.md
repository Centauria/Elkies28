# Direction I: checked downstream endpoint assembly

> **Integration update.** The former analytic-cache limitation below was
> resolved by the targeted build recorded in `../AnalyticDictionary/`.
> Its eleven standard-axiom dictionary/stabilizer checks now succeed.
> The arithmetic and literal-quotient assembly gaps below remain open;
> no statement about the old cache is a claim about the current cache.

## Result

This is a substantial conditional component, **not** a proof of
`ERHLiteratureInputs.DKSWDyadicUnits`, DKSW Theorem 1.1, ERH, or Elkies28.

`EndpointFromPrincipalCorrection.lean` proves
`DKSW.Endpoint.exists_standard_unit_of_h10_word` on the actual dyadic layer.
Under the literal `[HasUnitSubStar E]`, the inputs are:

1. a genuine fractional-ideal equation (10), with the original smooth unit `z`
   and the actual `(1+c)` correction;
2. the equality of the refined ideal divisor with the genuine
   `ThetaDivisor.orbitWordDivisor` of a selected completely split prime;
3. for an arbitrary character target `L`, the equality of the raw
   `layerLabelEquiv` coefficient sum with `L / 2^(n-2)`.

The conclusion constructs an actual `u : (layerField 2 E b)ˣ` and proves all of:

* valuation one at every finite place whose base prime differs from that of P;
* norm one under every complex ring embedding;
* the unscaled inverse-orbit character reading on the actual
  `RibetLayerGroup`, including the `g⁻¹ • P` action;
* the valued congruence at every place in the literal `layerPlacesAbove`.

The off-support condition is derived from the explicit orbit divisor, not
assumed.  The power identity reindexes the character sum through `g ↦ g⁻¹`
without changing the inverse-label coefficients incorrectly.

## New normalization step

DKSW (11) has `Θ / 2^(n-2)`, whereas the literal endpoint uses the unscaled
analytic reading.  `RefinedUnitPower.lean` proves that the standard unit is the
`2^(n-2)` power of the refined unit for `n ≥ 2`.  Its
`exists_layer_pow_unit_of_refined` specializes this to the real layer and
`g⁻¹ • P`.

The general source theorem's `n = 1, F = Q` case is not solved here.  For the
literal project endpoint it is unnecessary: `HasUnitSubStar` implies
`2 ≤ finrank ℚ (maximalRealSubfield E)`.  The composition uses m11's checked
`DKSW.SemanticAudit.two_le_finrank_maximalRealSubfield`; no live classical
Stickelberger branch is introduced.

## Verification

Both files were built with Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`,
using the pinned Lake LP in `lean-path.txt`, guarded by `compile.lock`.
Logs:

* `RefinedUnitPower.log`: seven declarations, all exactly
  `propext, Classical.choice, Quot.sound`.
* `EndpointFromPrincipalCorrection.log`: three declarations, all exactly the
  same standard axioms.
* `EndpointInspect.log`: elaborated main signature plus axiom reinspection.
  It confirms that q is explicitly quantified and that no placeholder survives.

`Inspect.log` also records the removal of an earlier hidden `sorry` caused by a
dropped section-notation q.  That version was rejected and rebuilt; the current
signature and axiom reports contain no `sorryAx`.

`ThetaDivisorReading.lean` is a byte-identical local copy of m9's accepted
component; `ThetaDivisorReading.provenance.sha256` and its clean log are
retained.  The other checked components used are m12's
`UnitFromPrincipalCorrection` and m11's `BaseCaseVacuity` (with its singular
unchanged `LatticeCovolumes` dependency).  The main theorem's axiom traversal
rechecks every declaration actually used from them.

## Deliberately remaining inputs

This component does **not** prove hfit, h9, the away-from-two relation, the
actual (10), the refined divisor identity, or the raw coefficient/analytic
identity.  It does not yet import the literal `DyadicUnitStatement`: the
required `RibetLayerEuler`, `RelSymbolUnramified`, and analytic dictionary
oleans are absent from the 467-module cached layer.  No replacement or copied
version of those definitions is used.

For a literal `DKSWDyadicUnits` assembly, the remaining work is:

1. supply the genuine arithmetic h10/refined-divisor step;
2. identify the raw coefficient sum with the scaled `layerEulerReading` using
   `dyadic_theta_all_complex_readings`;
3. transport between the finite quotient Q and the actual RibetLayerGroup via
   `layerQuotientRestriction`, and insert the exact q,p,P/stabilizer premises
   in their original order.

These are separate upstream obligations, not hidden hypotheses of a claimed
full DKSW proof.
