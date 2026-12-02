# Normalized coefficient/ideal bridge (direction 5, m8)

## Result

`NormalizedCoefficientIdealBridge.lean` proves a new selected-prime normalized
coefficient/ideal bridge on the actual dyadic layer.  Its main declaration is

`DKSW.NormalizedBridge.exists_unit_of_h10_integral_normalization`.

Given an **actual equation (10) on the selected prime ideal**, the source-shaped
integral normalization
\[
((1-c)\delta)\,2^{n-2}=\operatorname{layerWord}(\theta),
\]
the complete-splitting hypothesis, and the original Dirichlet data, it returns
an actual layer unit with all four literal local conclusions used by
`DKSWDyadicUnits`: off-base-prime valuation one, all complex norms one, the
inverse-orbit `layerEulerReading`, and the smoothing congruence.

This is a genuinely improved conditional component, not a proof of DKSW's
global Fitting input, full-dual membership, or `DKSWDyadicUnits`.

## What is newly proved

1. `layerWord_coeff`, `wordCoefficients`, and
   `layerWord_wordCoefficients` extract an ambient label function from an
   arbitrary integral group-ring element and reconstruct that element exactly.
   Unrealized labels are assigned zero rather than forced to satisfy a divisibility
   statement.

2. `wordCoefficients_normalized` and
   `scaled_raw_character_sum_of_integral_normalization` derive the coefficient
   law and raw character sum using normalization only on realized layer labels.
   The former endpoint assumption `∀ r, N θ' r = θ r` was stronger than its
   consumer: analytic sums only meet realized labels.
   `refined_label_reading_of_integral_normalization` then invokes the genuine
   all-complex-character Dirichlet dictionary.

3. `selectedPrimeDivisor`/`selectedPrimeIdeal` use the checked ideal/divisor
   equivalence to construct a genuine fractional ideal with divisor
   `Finsupp.single P 1`, assuming exactly `P ∉ layerPlacesAbove 2 E b q`.
   `selectedPrime_notMem_layerPlacesAbove` derives this condition from
   `P.below F = p` and `p ≠ q`.

4. `idealDivisorOff_layerWord_smul_of_single` proves equality of actual divisors
   for the full integral group-ring action, with the transported stable module
   and `AddSubmonoidClass.coe_finsetSum` coercion retained.  Its specialization
   `idealDivisorOff_one_sub_conj_normalized_selectedPrime` **constructs** the
   former `hθdiv` premise from `(1-c)δ`; it is not assumed.

5. The main theorem composes these two new producers with the accepted
   `exists_standard_unit_of_h10_word` and quotient reindexing.  Compared with
   `EndpointNormalizedAssembly`, it removes the independent `hθdiv`, the freely
   chosen `θ'`, and the all-label `Nθ'=θ` assumptions, and fixes `x` to the
   selected prime ideal rather than leaving it arbitrary.  Its sole
   normalization premise is the source-shaped group-ring product above.

## Exact boundary / first remaining deep edge

The theorem does **not** manufacture its equation-(10) premise or its global
integral normalization.  R21's full-ray transport supplies divisor-class
corrections from genuine one-real-place and away-from-two annihilation inputs;
it is not silently identified here with an unconditional selected-prime h10.
The accepted one-fibre normalization still consumes raw fully marked Fitting
membership and produces a dyadic-minus-ring factor.  Its general nonsplit Ribet
membership, the genuine same-class full-dual input, and the exact route from
these global inputs to the selected-prime integral h10 remain outside this
component.  No odd-guarded statement, desired unit, hfit/h9/unit synonym, or
classical `n=1` exclusion trick is used as a producer.

## Verification

Run `./replay.sh`.  It checks Lean 4.36.0 `611c117b`, Mathlib `fc4f59e5`,
DedekindZeta `15f9d0d3`, and rejects inherited `/opt` library paths.  The replay
recompiles two byte-identical small accepted dependencies, the complete bridge,
and `Inspect.lean`; it does no Lake update or full-library build.

- `NormalizedCoefficientIdealBridge.log`: 13 new axiom reports.
- `Inspect.log`: full main signature plus a fresh axiom report; no hidden
  `sorry`, in particular no binder lost through a local notation.
- `replay.log` ends with
  `M8_NORMALIZED_BRIDGE_OK: 13 bridge reports plus full-signature reinspection; standard axioms only.`
- Every report contains only `propext`, `Classical.choice`, `Quot.sound`.
- The replay rejects `sorry`, `admit`, new `axiom`, `native_decide`, `opaque`,
  `unsafe`, compiler errors, and `sorryAx` in the retained evidence.
- `Sources.sha256` records all newly compiled or byte-copied sources.

Only single-file `-R`-scoped builds were used; no shared heavy build was needed.
The merged dependency root lives under this member directory and leaves every
shared cache and other member directory unchanged.  No git commit, push, or
external publication was performed.
