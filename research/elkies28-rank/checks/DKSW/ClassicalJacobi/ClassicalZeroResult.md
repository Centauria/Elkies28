# Classical `L(χ,0)` and Jacobi/Euler consequences

## New checked mathematics

`ClassicalDirichletZero.lean` adds seven declarations. The pointwise sawtooth boundary value is an **explicit hypothesis**, not a definition or a new axiom:

```lean
hsin : ∀ x : ℝ, x ∈ Set.Ioo 0 1 →
  HurwitzZeta.sinZeta x 1 = (π : ℂ) * (1 / 2 - (x : ℂ))
```

This is exactly the remaining input being addressed by d3. No other analytic input is assumed.

First, `hurwitzZetaOdd_zero_eq_sinZeta_div_pi` evaluates the odd Hurwitz functional equation at `s = 1`:

```text
hurwitzZetaOdd a 0 = sinZeta a 1 / π.
```

The proof checks the nonpole condition using real parts and evaluates `Gamma 1`, `sin(π/2)`, and `(2π)^(-1)`. For a nonzero residue `a : ZMod N`, the sawtooth value therefore gives

```text
hurwitzZetaOdd (ZMod.toAddCircle a) 0 = 1 / 2 - a.val / N.
```

`LFunction_apply_zero_of_odd_of_sinZeta` then proves, for every odd function `Φ : ZMod N → ℂ`,

```text
ZMod.LFunction Φ 0 = -(∑ a : ZMod N, Φ a * a.val) / N.
```

At residue zero, `Φ 0 = 0` follows from oddness, so no unjustified endpoint sawtooth substitution occurs. After expanding the odd `ZMod.LFunction`, the constant sum is `(1/2) * ∑ Φ`, which vanishes by reindexing under negation. This yields the Dirichlet specialization

```text
χ.LFunction 0 = -(∑ a : ZMod N, χ a * a.val) / N
```

for odd `χ`. It is the required first generalized Bernoulli formula, with the sign and modulus normalization checked by Lean.

Combining this with the already accepted finite floor formula gives the new direct dictionary

```text
∑ a : ZMod N, χ a * floorDiff c (ofZMod N a)
  = -2 * (c - (χ c)⁻¹) * χ.LFunction 0
```

for odd `χ` and `c.Coprime N`. Thus after d3's single pointwise boundary theorem, neither a separate Hurwitz-at-zero theorem nor a separate Bernoulli/`L`-value theorem remains on this route.

## Depleted level/Euler formula

The module also proves oddness under `changeLevel`, by evaluating the unit `-1`, and the new formula `bernoulli_sum_changeLevel_zero`: if `M ∣ N` and `χ` is odd modulo `M`, then

```text
-(∑ a : ZMod N, changeLevel hMN χ a * a.val) / N
  = (-(∑ a : ZMod M, χ a * a.val) / M) *
       ∏ p ∈ N.primeFactors, (1 - χ p).
```

This uses the genuine `DirichletCharacter.LFunction_changeLevel` theorem at zero and the Bernoulli formula proved above. The finite product is not interchanged with an infinite sum, and imprimitive and primitive-level Bernoulli sums are not confused. At primes already dividing `M`, `χ p = 0`, so the corresponding displayed factors are one; no removal or reindexing of `N.primeFactors` is concealed.

## Verification and hashes

`replay.sh` uses `elan run leanprover/lean4:v4.36.0`, the Lake-derived `LEAN_PATH` from `.scratch/dk-sw-layer-36/source`, `-R` for each source root, and the shared `compile.lock`. It recompiles the unchanged accepted `ClassicalFloorDiff.lean` and then the new module into this member's own `build/`.

The fresh run succeeded. `Build.log` checks all 15 axiom reports (eight accepted prerequisites and seven new declarations). Every report is a subset of `{propext, Classical.choice, Quot.sound}`; there is no `sorryAx`. The audit rejects `sorry`, `admit`, new `axiom`, `opaque`, `unsafe`, and `native_decide`. `Sources.sha256` records the hashes of both files.

## Exact remaining boundary

This is not yet an unconditional `sinZeta` continuation theorem, a rational-cyclotomic Artin–Hecke/Dirichlet identification, or a final Brumer–Stark `T`-congruence. Those are not silently introduced as hypotheses except for the displayed `hsin`; the latter two remain genuinely open. The contribution is the checked normalization, odd finite-sum, direct Jacobi–Dirichlet, and imprimitive Euler arithmetic needed after d3's continuation edge.
