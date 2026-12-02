# Direction 3: normalized one-real Fitting annihilation on the full dyadic ray dual

## Result

`RealPlaceFullRayTransport.lean` adds three standard-axiom declarations to a private copy of the accepted M5 module.

### 1. Instance-independent group-ring expansion

`DKSW.IdeleIdealTransport.classProjection_support_smul` proves

```lean
classProjection FB V (θ • x) =
  θ.coeff.sum (fun s a ↦ a • fullAutRayAction b q s (classProjection FB V x)).
```

The expansion is along the finite support of the actual integral group-ring element. It does not choose an enumeration of the finite Galois group. This avoids making a downstream declaration depend on a private `Fintype` instance baked into an earlier checked module.

### 2. General `ℤ₂`-character annihilation

`DKSW.IdeleIdealTransport.full_ray_character_sum_of_realPlace` takes annihilation by `θ` on the genuine one-real-place, empty-finite-set assembled cone and a homomorphism `ψ` from the full idelic ray class group to **any** `ℤ_[2]`-module satisfying `ψ ∘ c = -ψ`. It returns

```lean
θ.coeff.sum (fun s a ↦ a • ψ (fullAutRayAction b q s y)) = 0.
```

The proof uses the accepted real-place Proposition 4.7 injection, rewrites its `rayNorm` to the genuine `(1+c)` correction, and evaluates the tensor-zero relation with `apply_eq_zero_of_one_tmul_eq_zero`. It is not the odd-primary `classProj` argument and contains no halving or odd-prime surjectivity assumption.

### 3. Normalized covariant Fitting input to bounded full-ray dual annihilation

`DKSW.IdeleIdealTransport.full_ray_boundedDual_sum_of_mem_fitt` starts with the actual membership

```lean
algebraMap ℤ[G] A θ ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] N),
A = minusGroupRing ℤ_[2] G c,
```

with an explicit `Module.Finite` witness on the same one-real, empty-finite-set module `N`. For every depth `B` and every genuine bounded full-ray minus character

```lean
ψ : rayClassDualMinus ℓ E ℤ_[2] b B ∅ T ...,
```

it returns the same finite-support contragredient/precomposition annihilation equation. There is no full-dual Fitting premise, no `Fact (ℓ ≠ 2)`, no `Localization.Away 2`, no `S₂` class-group localization, and no hidden unit or ideal-equation assumption.

The theorem is meaningful at `ℓ = 2`: the coefficients are literally `ℤ_[2]`, and the bounded modules are `2^B`-torsion. Although stated uniformly in the layer parameter, no odd-prime guard is used to make the dyadic instance vacuous.

## Verification

Run

```sh
./replay-normalized.sh
```

The successful terminal receipt is

```text
NORMALIZED_DUAL_REPLAY_OK: 5 standard-axiom reports; clean rebuild.
```

The current replay log `build/RealPlaceFullRayTransport.normalized.log` contains clean reports for the three new declarations and for the two retained Proposition 4.7 transport declarations. Every list is contained in `{propext, Classical.choice, Quot.sound}`. The replay checks the exact Lean 4.36.0 toolchain, pinned Mathlib/DedekindZeta commits, retained M5 objects, forbidden constructs, object existence, and source hashes.

The accepted M5 source is retained in the file so that its local `Fintype` instance identities are reused exactly. Rebuilding it also independently rechecked those two original declarations. The genuinely new work is appended after the original Proposition 4.7 results.

## Exact remaining boundary

This is a normalized **annihilation** component, not a Fitting equality, not a proof of DK13 membership, and not `DKSWDyadicUnits`.

The premise is the normalized covariant member on the one-real-place cone with **empty finite exceptional set**. The current fully marked normalized construction instead passes through the cone retaining dyadic finite places. Producing the required one-real `S = ∅` member from that older construction still needs the correct finite-place deletion/transpose/Euler correction arithmetic; identifying these cones would skip a real theorem. General nonsplit fully marked Ribet/Fitting membership remains deep.

Consequently this component closes the subsequent full-ray `ℤ₂`-character and bounded-minus-dual transport edge, but it does not by itself produce the global arithmetic member, selected-prime equation (10), away-from-two membership, or the final unit theorem.
