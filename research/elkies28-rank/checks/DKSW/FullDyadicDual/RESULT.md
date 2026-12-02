# Direction B: unbounded full-dual dyadic annihilation

## Result

`FullDyadicDual.lean` proves
`DKSW.FullDyadicDual.one_tmul_fullDualWord_eq_zero_of_mem_fitt` under the same
normalized one-real-place, empty-finite-set covariant Fitting premise as R32's
`full_ray_boundedDual_sum_of_mem_fitt`.

For **every unbounded anti-invariant `Q/Z`-character** `f` of the full
`S = ∅` idelic ray-class group, the conclusion is

```lean
(1 : ℤ_[2]) ⊗ₜ[ℤ] fullDualWord b q θ f = 0.
```

Here `fullDualWord` is the finite `θ.coeff.support` sum of precompositions by
the actual `fullAutRayAction` on the layer. There is no depth `B`, no
`Fact (ℓ ≠ 2)`, no `Localization.Away 2`, and no bounded-character quantifier
in the conclusion. This is the dyadic tensor form of DKSW Theorem 2.4(8)'s
full-dual annihilation statement. It is not obtained by merely renaming R32's
bounded dual.

## New proof steps

1. `fullAutRayAction_commutes_star` and `classProjection_fullStar` prove that
the actual full-ray Galois twists commute with complex conjugation. Hence
`fullDualTwist` preserves anti-invariant unbounded characters and
`fullDualWord` is an element of that same full dual.
2. `PrimaryKernel.lean` constructs primary projection from arbitrary `Q/Z`
characters to `ZMod (2^B)` characters and proves compatibility with
precomposition.
3. The CRT lemma `nsmul_eq_zero_of_primaryCharacter_eq_zero` shows that a
character in the primary-projection kernel is killed by the complementary
factor `t`, where the original exponent is `2^B * t` and `2^B` is prime to `t`.
4. `one_tmul_eq_zero_of_primaryCharacter_eq_zero_two` combines this with the
accepted dyadic integral kernel. Since `t` is odd, `1 ⊗ f = 0` after scalar
extension to `ℤ_2`, **without any depth bound** on `f`.
5. `layerBoundedProjection` puts the primary component in the literal bounded
`rayClassDualMinus` type consumed by R32. The full-ray modulus is supplied by
`SelmerLayer.fullModulus`. `primaryCharacter_fullDualWord_apply` identifies the
projected full-dual word with exactly R32's finite-support sum.

## Scope and non-claims

- This strengthens bounded dyadic character annihilation to unbounded full-dual
  dyadic annihilation. It does **not** prove a full-dual Fitting-ideal
  membership; annihilation alone is weaker than Fitting membership in general.
- It does **not** prove the remaining `AwayTwo` / `DK13LayerStatement` input.
  The CRT argument cannot be transposed to `Localization.Away 2`: odd-order
  torsion survives that localization, whereas it vanishes after tensoring with
  `ℤ_2`.
- It does not produce the covariant one-real Fitting member, change marked
  places, normalize `δ`, construct units, or prove `DKSWDyadicUnits`.
- No split/saturated assumption or classical Jacobi argument is used.

## Verification

The successful checked build is in `build/FullDyadicDual.log`; its main and six
auxiliary declarations all have only `propext`, `Classical.choice`, and
`Quot.sound`. `build/Inspect.log` records the expanded main signature and ten
axiom reports, including the primary-projection kernel lemmas. The main build
used Lean 4.36.0 (`611c117b`), Mathlib `fc4f59e5`, DedekindZeta `15f9d0d3`, and
the accepted M5/R32 sources. It took about 7m34s and 13.6 GB maximum RSS.

`./replay.sh` completed a separate rebuild in `replay-build/` in about 10m47s.
Its terminal receipt in `replay.log` is
`M8_FULL_DYADIC_DUAL_REPLAY_OK: clean rebuild; 26 standard-axiom reports.`
The script checked the pins, rebuilt the one uncached generic dual module, R32,
the new files, and an independent signature inspection under the shared compile
lock. The 26 reports comprise 5 retained R32, 4 primary kernel, 7 full dual, and
10 independent signature reports. The script also checked forbidden constructs
and recorded `sources.sha256`.
