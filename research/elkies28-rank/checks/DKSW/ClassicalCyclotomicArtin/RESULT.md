# Cyclotomic Artin–Dirichlet identification with exact modulus depletion

## Outcome

Three new Lean modules prove a genuine part of the separate classical
`F = Q, n = 1` arithmetic interface: the primitive Artin `L`-function of a
rational cyclotomic character, after depletion at **every place containing its
chosen modulus**, is the Dirichlet `L`-function of the associated character at
that same, possibly imprimitive, modulus.  This includes at `s = 0`.  The odd
Bernoulli and Jacobi finite-sum formulas are then obtained from the already
accepted R35 dictionary.

This is not an assertion of the general classical Brumer–Stark theorem, of
`ERHLiteratureInputs.DKSWDyadicUnits`, of ERH, or of an Elkies/rank result.

## New sources

* `ClassicalCyclotomicArtin.lean`: constructions, local Euler factors, and the
  real convergence-half-line comparison.
* `ClassicalCyclotomicArtinZero.lean`: analytic continuation of the comparison
  to zero and an unabbreviated exported zero equation.
* `ClassicalCyclotomicArtinBernoulli.lean`: oddness dictionary and the odd
  Bernoulli/Jacobi consequences.
* `Inspect.lean`: 14 axiom reports and four expanded signatures.

The six analytic prerequisites rebuilt by the replay are the accepted R31/R34 /
R35 files in `research/elkies28-rank/checks/DKSW/ClassicalJacobi`.  They are not
represented as new work.

## Exact interface

Let `M ≠ 0` and

```lean
ψ : (ZMod M)ˣ →* Multiplicative QZ.
```

The new `cyclotomicQZChar ψ` is `ψ` composed with the actual
`cyclotomicCharMod Ω M`.  The new `cyclotomicDirichletCharacter ψ` is the usual
Dirichlet character obtained from `qzToComplex.comp ψ` and extension by zero.
There are no faithfulness or primitivity hypotheses.  The equivalences

```lean
cyclotomicQZChar_eq_zero_iff
cyclotomicDirichletCharacter_eq_one_iff
```

identify triviality on both sides.

For a finite place `v`, `artinEulerCoeff χ v` is `χ(Frob_v)` when `χ` is
unramified at `v`, and zero otherwise.  The finite set `modulusPlaces M` is
exactly `{v | (M : 𝓞 ℚ) ∈ v.asIdeal}`.  The depletion is

```text
artinDepletion M χ s =
  ∏ v with M ∈ v, (1 - artinEulerCoeff χ v * Nv^(-s)).
```

### Local coefficient equality

`indicator_artinEulerCoeff_cyclotomic` proves that erasing the complement of
`modulusPlaces M` from the primitive Artin coefficient gives precisely

```text
normRayClassChar ℚ (cyclotomicDirichletCharacter ψ) v.asIdeal.
```

Away from the modulus, the proof uses `IsFrob.cyclotomicCharMod_eq` to evaluate
the cyclotomic character at Frobenius as `v.q`.  At a modulus place it proves
`v.q ∣ M` and hence that the Dirichlet character vanishes.  This explains why
no primitive-versus-imprimitive correction is lost.

### Real and zero-value comparisons

For real `x > 1` and nontrivial `ψ`,

```lean
artinDepletion_mul_artinHeckeL_eq_dirichlet_real
```

states

```text
artinDepletion M (cyclotomicQZChar ψ) x *
    QZChar.artinHeckeL (cyclotomicQZChar ψ) x =
  (cyclotomicDirichletCharacter ψ).LFunction x.
```

`artinDepletion_mul_artinHeckeL_zero_eq_dirichlet` gives exactly the same
unabbreviated equation at `0`.  The proof uses the actual
`QZChar.artinHeckeL_eq_eulerProd`, `New.eulerProd_erase`, and the existing
rational `isEntireRayHeckeL_norm_rat` identification.  Continuation uses the
identity principle on `{1}ᶜ` with the explicit real sequence
`z_n = 2 + 1/(n+1)` tending to `2`.  It does not assign a fictitious complex
analytic meaning to the real-only `eulerProd`.

The nontriviality condition remains visible: the primitive Artin function is
regular, while the principal Dirichlet `L`-function has its pole at `1`.

### Odd Bernoulli and Jacobi formulas

Assuming nontrivial `ψ` and oddness of the associated Dirichlet character,
`depletedCyclotomicArtinL_zero_eq_bernoulli_sum` rewrites the depleted Artin
value as

```text
-(∑ a : ZMod M, χ a * a.val) / M.
```

For `c.Coprime M`,
`sum_mul_floorDiff_eq_neg_two_mul_mul_depletedCyclotomicArtinL` proves

```text
∑ a, χ a * floorDiff c (ofZMod M a)
  = -2 * (c - (χ c)⁻¹) * depletedCyclotomicArtinL ψ 0.
```

`cyclotomicDirichletCharacter_odd_iff` expresses oddness directly as
`qzToComplex (ψ (-1)) = -1`.  The signs, inverses, level and depletion are not
changed.

## Verification

From the repository root, run:

```sh
bash .ultramath/smx5q390f/m8/replay.sh
```

The final fresh replay succeeded under Lean `4.36.0` (`611c117b`) using the
pinned `.scratch/dk-sw-layer-36/source` environment, `-R` on every source root,
and `.scratch/dk-sw-layer-36/compile.lock` via `flock`.  It rebuilt ten modules
from source, including the six accepted analytic prerequisites, and produced
all nonempty `.olean` files in `replay-build/`.

`Replay.log` ends with:

```text
M8_REPLAY_OK: 47 standard-axiom reports, including 20 for the new cyclotomic Artin development.
```

The 20 reports for the new development include repeated reports from `Inspect`;
there are 14 distinct inspected new declarations.  Every report contains only
`propext`, `Classical.choice`, and `Quot.sound`.  The source audit rejects
`sorry`, `admit`, custom axioms, `opaque`, `unsafe`, and `native_decide`.
`ReplaySources.sha256` records the exact new and accepted source hashes, and
`Toolchain.log` records the compiler.

## Remaining scope

* The equality is for **complete modulus depletion**.  No undepleted primitive
  Artin `L`-function is equated with an arbitrary imprimitive Dirichlet
  `L`-function.
* This does not prove the final Jacobi-unit `T`-smoothing congruence, does not
  construct the general classical Brumer–Stark unit, and does not join the
  character sum to all project-specific layer quotient enumerations.
* No nonsplit normalized covariant Fitting member, full-dual Strong
  Brumer–Stark input, selected-prime `h₂`/`haw`, or complete DKSW unit is
  claimed.
