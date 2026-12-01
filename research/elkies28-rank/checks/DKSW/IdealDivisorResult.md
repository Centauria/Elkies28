# DKSW direction B: fractional-ideal/divisor bridge

## Result

`IdealDivisorBridge.lean` supplies a compiling direct bridge from genuine nonzero multiplicative fractional ideals to the existing additive Brumer–Stark divisor and ray-class interfaces.

The construction uses the actual Mathlib definitions `FractionalIdeal.count`, `FractionalIdeal.finite_factors`, `FractionalIdeal.count_finsuppProd`, and `FractionalIdeal.finprod_heightOneSpectrum_factorization'`. Exponents are signed integers; no integral-ideal or positivity assumption is made.

### Canonical equivalences

- `idealDivisorEquiv` is an additive equivalence
  `Additive (FractionalIdeal R⁰ K)ˣ ≃+ (HeightOneSpectrum R →₀ ℤ)`.
  Addition on the left is multiplication of nonzero fractional ideals.
- `fractionalIdealsOff R K T` consists of units of fractional ideals with `count K v I = 0` for every `v ∈ T`.
- `idealDivisorOffEquiv H T` restricts this to
  `fractionalIdealsOff H T ≃+ New.BrumerStark.divisorsOff H T`.

This is distinct from the already existing idelic bridge `ideleRayClassGroupEmptyEquivBrumerStark`: the development called `IdealRayClassGroup` there is itself defined as a divisor quotient, not as a quotient of `FractionalIdeal` units.

### Exact R4/R5 descriptors and class kernel

For a number field `H`, take:

```lean
M := fractionalIdealsOff (R := 𝓞 H) (K := H) T
P := principalIdealDivisors H T
```

`principalIdealDivisors` is the pullback of the unchanged source `New.BrumerStark.principalDivisors` along `idealDivisorOff`. It is not merely a renamed arbitrary subgroup. The theorem `mem_principalIdealDivisors_iff` proves:

```lean
I ∈ P ↔ ∃ z : New.BrumerStark.smoothUnits H T,
  principalIdealOff H T z = I
```

Here `principalIdealOff` is the canonical `Units.mk0` of `FractionalIdeal.spanSingleton (𝓞 H)⁰ (z : H)`. The theorem `idealDivisorOff_principalIdealOff` identifies its signed divisor exactly with `New.BrumerStark.divD H T (Additive.ofMul z)`. This uses R6's honest `neg_log_valuation_eq_count`; the only additional normalization lemma identifies source `ordAt` with `-log` of the same finite-place valuation.

`fractionalIdealClass H T` maps `M` to the unchanged R5 type `DKSW.RayClassObject.DivisorRayClass H T`. It is surjective, and:

- `fractionalIdealClass_eq_zero_iff` identifies its kernel with `P`;
- `zero_class_principalIdealOff` supplies the actual smooth-unit generator;
- `fractionalIdealClass_eq_iff_sub_mem` gives the equality criterion by difference in `P`.

For an arbitrary declared commutative-ring module structure on `M`, `principalSubmoduleOfStable H T A hP` packages `P` as an `A`-submodule only under the explicit hypothesis `hP` that the action preserves `P`. No Galois action is constructed.

The composition theorem `exists_smooth_principal_correction_of_minus_annihilation` applies R4 with exactly these `M,P`. Given R4's fully typed minus-quotient annihilation hypothesis for `δ,c,x`, it returns `z : smoothUnits H T` and `a : M` satisfying:

```lean
δ • x = (principalIdealOff H T z : M) + (1 + c) • a
```

Thus the principal correction in the ideal-level (10)-shaped equation has the required source congruence predicate by construction.

## Verification

The final replay log is `IdealDivisorBridge.replay.log`. On Lean 4.33.1 the final saved source compiled to `build/IdealDivisorBridge.olean`; every printed main declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`. A scan found no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or `unsafe` tokens.

Source SHA-256:

```
ca9cfbdc05c60bd9882b6414df72adfa91aa58f6ca6ae83806f3e7e3599251a4
```

Artifacts and all rebuilt dependency oleans remain in `.ultramath/smx4mikcp/m2/`; `dependency-build.log` records those serial dependency builds. No commits, branches, pushes, public notes, upstream rebuilds, or changes to the accepted checkpoint files were made.

## Residual hypotheses / non-claims

This does not produce the source (9) annihilation, DKSW Theorem 2.4, a `T`-stable group-ring action, or stability of `P`: those are explicit inputs where needed. It does not prove a dyadic-unit existence statement, archimedean bounds, nonarchimedean transport, character/L-value identities, or the `n = 1` case. The result is the compiled ideal/divisor/class bridge and its conditional R4/R5 algebraic consequence only.
