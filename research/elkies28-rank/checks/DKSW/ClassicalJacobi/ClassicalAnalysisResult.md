# Direction 6: classical Jacobi/Fourier components

## Proved results

All declarations below are actual Lean 4.36 proofs, with no new hypotheses or
axioms. They do not use the `HasUnitSubStar` exclusion of the specialized
endpoint.

### Finite Jacobi coefficient dictionary

`ClassicalFloorDiff.lean` proves, for an odd `χ : DirichletCharacter ℂ N` and
`c.Coprime N`,

```
∑ a : ZMod N, χ a * (floorDiff c (ofZMod N a) : ℂ) =
  2 * (c - (χ c)⁻¹) * (∑ a : ZMod N, χ a * (a.val : ℂ)) / N.
```

The theorem is `New.OddPart.sum_mul_floorDiff_eq_bernoulli_sum`.
It uses two genuine finite reindexings, `a ↦ -a` and `a ↦ c*a`, and the exact
carry formula `floor(c⟨x⟩) = c⟨x⟩ - ⟨c*x⟩`. Seven supporting declarations are
included. This is the coefficient formula needed for the Jacobi prime-orbit
valuations, not a repackaging of `floorDiff` or a new L-value input.

### Conditional B1 Fourier limit

`ClassicalAbelBoundary.lean` proves a general unit-circle conditional limit by
Dirichlet's test and identifies it by Abel's limit theorem:

```
Tendsto (fun n => ∑ i ∈ range n, z^(i+1)/(i+1)) atTop (𝓝 (-log(1-z)))
```

in existential `l` form, for `‖z‖=1`, `z≠1`, and `1-z ∈ slitPlane`.
`ClassicalSawtooth.lean` then proves, for `0<a<1`,

```
Tendsto (fun n => ∑ i ∈ range n, sin(2π(i+1)a)/(i+1)) atTop
  (𝓝 (π*(1/2-a))).
```

It also proves `arg(1-exp(2πia)) = πa-π/2` and the required slit-plane
membership. This is precisely a natural-partial-sum statement, not an invalid
unconditional `HasSum` assertion for a conditionally convergent series.

## Verification

The three modules were rebuilt from the recorded sources with
`leanprover/lean4:v4.36.0`, `lake env`'s pinned `LEAN_PATH`, `-R` pointing to
this directory, and no dependency changes. Their `.olean` files are present.
`audit.py` checks all 13 principal declarations: every `#print axioms` list is a
subset of `{propext, Classical.choice, Quot.sound}`. It also rejects `sorry`,
`admit`, new `axiom`, `opaque`, `unsafe`, and `native_decide`; the audit reports
`AUDIT_OK`. See the three `.log` files, `audit.log`, and
`sources-and-logs.sha256`.

## First remaining gap and scope

This does **not** yet prove the general classical `n=1,F=ℚ` theorem or
`layerEulerReading`. The next required analytic edge is to identify the
`sinZeta a 1` continuation with the just-proved conditional partial-sum limit.
Mathlib has `hasSum_nat_sinZeta` only for `1 < s.re`, and the local source search
found no sinZeta–log or Dirichlet-series boundary-continuation theorem.

After that edge, the formula `sinZeta a 1 = π*(1/2-a)` yields the missing
`HurwitzZeta ... 0` value and hence, by unfolding `ZMod.LFunction` and summing
against an odd Dirichlet character,

```
χ.LFunction 0 = -(∑ a : ZMod N, χ a * (a.val : ℂ)) / N.
```

Combining this with `sum_mul_floorDiff_eq_bernoulli_sum` gives the direct
Jacobi-to-Dirichlet-L dictionary. The remaining rational-layer identification
of Dirichlet L with `QZChar.artinHeckeL`, the depleted/smoothing Euler factors,
and the final T congruence are still unproved and are not concealed as inputs.
