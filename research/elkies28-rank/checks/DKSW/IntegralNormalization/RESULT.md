# H: exact integral normalization from dyadic and Dirichlet data

## New result

`DirichletIntegralNormalization.lean` proves
`DKSW.Adversarial.exists_exact_layerWord_normalization_of_dyadic_of_dirichlet`.
For `n = [E^+ : ℚ] ≥ 2`, it consumes the actual R25 normalization
\[
  \delta\,2^{n-1}=\operatorname{algebraMap}(\Theta),\qquad
  \Theta=\operatorname{inverseClassTheta}(\theta),
\]
in `minusGroupRing ℤ_[2] G c`, together with the original smoothed Dirichlet
hypotheses `hη, S, hS, hq₁, hq₂, hz, hθ`.  It produces an **integral**
`ε : ℤ[G]` with both conclusions:
\[
  \operatorname{minusGroupRingMap}([\varepsilon])=\delta,
  \qquad
  ((1-c)\varepsilon)\,2^{n-2}=\operatorname{layerWord}(\theta).
\]
The second equation is in `ℤ[G]`, not in the dyadic-minus quotient.  This is
the source-shaped normalization consumed by
`NormalizedBridge.exists_unit_of_h10_integral_normalization`.

The proof combines the independently written m6 integral-saturation lift with
a new analytic parity producer.  The saturation sources were independently
recompiled during this replay; authorship of that lift is not reassigned here.

## The genuinely new analytic parity input

`LayerWordParity.lean` proves
`DKSW.Adversarial.one_add_conj_mul_inverseClassTheta_eq_zero` from exactly the
raw Dirichlet data above, with no additional hypothesis:
\[
 (1+c)\,\operatorname{inverseClassTheta}(\theta)=0
 \quad\text{in }\mathbb Z[G].
\]
It first proves coefficientwise
`((1+c) ∑ a_s[s])_t = a_t + a_{c t}` and then applies the genuine
`DyadicEvenVanishing.smoothed_conj_eq_neg` through `layerQuotientEquiv` and the
inverse-label dictionary.  Thus the oddness needed by integral saturation is
no longer an independent missing input.

## Adversarial content and non-vacuity

`IntegralNormalizationObstruction.lean` shows why the parity cannot be omitted.
For every commutative group `G` and `c : G`, the raw element `1+[c]` maps to
zero in the actual integral minus quotient, yet there are no `ε,N` with
`((1-c)ε)N = 1+[c]`: augmentation is zero on the left and two on the right.
Consequently arbitrary quotient equalities cannot be promoted to raw integral
normalizations.  A companion theorem gives the exact descent when the proved
parity is present; cancellation is only of the integer scalar two, never of a
group-ring/Euler factor.

The file also proves the generic quotient-normalization necessary condition
`(1+c)θ = 0` whenever an exact `(1-c)` normalized representative exists, and
`exact_integral_normalization_of_corrected_two_mul`, which converts a retained
norm correction and parity to the exact raw identity.

## Scope

This closes the dyadic-minus-to-integral **normalization** edge leading to the
selected-prime bridge.  It does not construct the independent selected-prime
equation (10), the fully marked Fitting member, the genuine full-dual input,
or a unit.  No cone is identified, no fully marked member is asserted, and no
unit theorem or `DKSWDyadicUnits` claim is made.

## Independent replay

Run `bash replay.sh` from this directory.  It recompiles m6's
`MinusGroupRingBasis`, `DyadicIntegralLift`, and
`ActualLayerIntegralNormalization` sources into this directory, then rebuilds
all three new source files and `InspectFinal.lean`.  It uses the pinned Lean
4.36.0 toolchain, the retained layer-36 `LEAN_PATH`, `-R` on every source root,
and the shared compile lock.  It does not write to m6 or the shared source
cache.

The successful receipt in `build/replay-audit.log` is:

```
M2_REPLAY_OK: 12 standard-axiom reports; sources and compiled inputs checked.
```

Every axiom report contains only `propext`, `Classical.choice`, and
`Quot.sound`.  `build/replay-InspectFinal.log` includes the complete main
signature.  `Sources.sha256` records all new and compiled dependency sources.
There is no `sorry`, `admit`, new `axiom`, `native_decide`, `opaque`, or
`unsafe` declaration in the new sources.  Earlier failed or queue-timeout logs
are not the evidence; the successful evidence is `build/replay-*.log` produced
by the complete script.
