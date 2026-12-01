# Direction G: forward theta/divisor character comparison

`ThetaDivisorReading.lean` is the checked deliverable. It uses the actual
`RibetLayerGroup`, `layerLabelEquiv`, `inverseClassTheta`, `primeAct`, `divAct`,
`divMap`, and finite-place valuations.

## Proved components

* `layerWord_eq_inverseClassTheta` identifies the explicit integral word with
  the source `inverseClassTheta` using the source sum over actual automorphisms.
* `orbitWordDivisor` evaluates that word on `Finsupp.single P 1` through the
  genuine source divisor action.
* On a free prime orbit, its coefficient at `s • P` is
  `θ ((layerLabelEquiv b s).val)⁻¹`.
* An honest equation-(11)-shaped equality of the source `divMap` with this
  divisor implies each orbit valuation and the full complex character sum.
* A `c`-even coefficient law implies that both the coefficient sum and the
  actual inverse-orbit unit valuation sum vanish at the trivial character.

No endpoint unit theorem, h9, hfit, analytic L-value identity, or desired
character identity is taken as an input. The equation-(11) principal-divisor
relation and the `c`-even coefficient law are explicit intermediate hypotheses.

## Exact remaining composition

The proved G-sum is the raw `word(θ)` sum documented in the source
`DyadicWordNonvanishing`. To obtain the literal quotient-indexed endpoint:

1. reindex by `s = layerQuotientRestriction q⁻¹` and apply the character at
   `s⁻¹`; the inverse label then becomes `layerPlusEmb q`;
2. apply the existing source theorem
   `ERH.LiteratureInputs.dyadic_theta_all_complex_readings` to identify the
   resulting sum with `layerEulerReading`;
3. compose the separately checked `(11)` power normalization, rather than
   confusing the refined `Θ/2^(n−2)` unit with the unscaled endpoint.

These analytic steps cannot currently be compiled against the prebuilt layer:
`New.Congruences.BrumerStark.AbelianClassNumberMinus` (which also declares
`layerPlusHom`, `layerPlusSubgroup`, and `layerPlusEmb`),
`New.Congruences.FirstOrder.RibetLayerEuler`,
`New.Congruences.FirstOrder.DyadicEvenVanishing`, and
`New.LiteratureInputs.DyadicLValueDictionary` have no `.olean` in the supplied
build. Their closure was intentionally not rebuilt independently.

`ThetaDivisorQuotient.lean` and its `.log` are only a failed dependency probe,
not a deliverable or a claimed theorem.

## Verification

`./replay.sh` rebuilds the one deliverable module with the mandated Lean
4.36.0 compiler and Lake-derived library path, checks the pinned revisions,
and audits all ten printed helper/principal results for at most `propext`,
`Classical.choice`, and `Quot.sound`.
