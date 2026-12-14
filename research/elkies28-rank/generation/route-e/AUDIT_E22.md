# Audit of E2.2: zero sums, truncation, and positivity

## Executive conclusion

There are three different proposals which must not be conflated.

1. **The original finite-truncation Borel--Caratheodory argument is not sufficient as written.**  Maximum modulus, Borel--Caratheodory, and one Cauchy estimate give a fixed-compact bound `H_R'/H_R = O(R^(p-1))`, with `p = 3/2` this is `O(R^(1/2))`, not `O(R^(-1/2))`.
2. **A canonical paired product would prove the required representation, but Mathlib has no general Hadamard factorization theorem.**  This route is rigorous but expensive, and a minimum-modulus or Jensen--Poisson component cannot be omitted.
3. **The repaired center-at-1 finite-truncation argument is mathematically sound and is the recommended route.**  The original Astra normalization was wrong, but the corrected version uses the maximum modulus principle on an outer disk, a zero-free inner disk, and vanishing at `1/2`, not at `1`.  It avoids infinite products, absolute convergence, minimum-modulus estimates, and zero-count asymptotics.

The repaired finite-truncation theorem, rather than `PairedZeroLogDerivRepresentation`, should be the eventual acceptance interface.  The latter remains a useful algebraic interface and records exactly what the older architecture still had to prove; it is not itself a proof of the analytic theorem.

## 1. The exact positivity theorem needed for E2

For an even entire function `E`, centered so that its zeros are `0` or `±iγ`, the older paired-zero formulation asks for

```
E'(z) / E(z) = 2 m₀ / z +
  ∑_{γ>0} m_γ * (1 / (z - iγ) + 1 / (z + iγ))
            = 2 m₀ / z + ∑_{γ>0} m_γ * 2z / (z² + γ²).
```

The required convergence is local, with absolute convergence after pairing.  For `Re z > 0`,

```
Re (2z / (z² + γ²)) = Re z / |z-iγ|² + Re z / |z+iγ|² ≥ 0.
```

Thus `Re (E'/E) ≥ 0`.  For real `x > 0`, put

```
a_γ(x) = m_γ * x² / (x² + γ²).
```

Then `x * Re (E'/E)(x) = 2m₀ + 2 * Σγ a_γ(x)`.  The already-proved algebraic identity `threePoint_zero_gap` in `proof/RouteE/ThreePointConcavity.lean` gives

```
a(1/4) ≤ (64/75) a(9/25) + (11/75) a(1).
```

Consequently, in the centered coordinates,

```
L(1/2) ≤ (45/32) L(3/5) - (11/32) L(1),
L(x) = Re (E'/E)(x).
```

For `E(z) = completedXi F (1/2 + z)`, these are the original abscissas `1`, `11/10`, and `3/2`.

For the quotient term `Y = X_H - X_K`, one needs either a representation of the entire completed quotient, or, more economically, common-index representations of H and K with `m_K(ρ) ≤ m_H(ρ)`.  The latter follows from an entire identity `completedXi H = completedXi K * B`; it does not follow from a factorization of the uncompleted functions alone.

## 2. Why the original truncation estimate fails

Assume `log M(R) = O(R^p)`.  Borel--Caratheodory converts a real-part upper bound for a disk logarithm into a modulus bound on a smaller disk, and Cauchy then differentiates it.  The unavoidable loss is one power of the radius:

```
H_R'/H_R = O(R^p / R) = O(R^(p-1)).
```

At `p = 3/2`, this is `O(R^(1/2))`.  The original argument therefore does not establish the claimed `O(R^(-1/2))`.

There is a separate correct tail estimate: Jensen plus `N(R) = O(R^p)` gives

```
∑_{|ρ|>R} m_ρ / |ρ|² = O(R^(p-2)),
```

which is `O(R^(-1/2))` at `p = 3/2`.  But identifying `H_R'/H_R` with this canonical-product tail already assumes the absence, or the prior control, of the exponential factor in Hadamard factorization.  It does not repair the direct finite-truncation estimate.

For a strict order-one assumption the original argument only gives `O(log R)` after differentiation.  One can instead apply the `1+ε` growth formulation with `ε = 1/2`; this is why `p = 3/2` appears.

## 3. Canonical-product route: valid, but not the first choice

A general theorem sufficient for the paired formulation would have the following shape (with `m` subsequently identified with the actual analytic multiplicities):

```
theorem pairedZeroLogDerivRepresentation_of_even_orderOne
    {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (heven : ∀ z, E (-z) = E z)
    (hgrowth : ∀ ε > 0, ∃ C, ∀ z,
      ‖E z‖ ≤ C * Real.exp (‖z‖ ^ (1 + ε)))
    (hzero : ∀ {z}, E z = 0 → z.re = 0) :
    ∃ (m₀ : ℕ) (m : ℝ → ℕ),
      PairedZeroLogDerivRepresentation E m₀ (fun γ : ℝ => γ) m
```

Using the canonical index type `ℝ`, with zero multiplicity away from the positive imaginary zeros, makes subtraction of H and K particularly simple.  An arbitrary enumeration theorem must also supply reindexing and multiplicity comparison.

A proof via the genus-zero paired product `P` and `Q = E/P` requires all of the following:

* convergence of the product from the zero-counting bound;
* a growth estimate for the zero-free quotient;
* exclusion of the remaining exponential factor, using evenness;
* differentiation of the product and identification of multiplicities.

The assertion `log |E/P| = O(R log R)` is not obtained by merely dividing an upper bound for E by an uninvented lower bound for P on every circle.  Near zeros, such a lower bound is false.  There are two standard ways to supply the missing input:

1. prove a canonical-product minimum-modulus estimate on admissible circles; or
2. use Jensen and a Poisson/L¹ argument, controlling the means of `log |P|` and then the positive part of `log |Q|`.

A global logarithm can be avoided by using local disk logarithms and higher Cauchy estimates.  Neither branch is presently packaged as a Hadamard theorem in Mathlib.  `proof/DedekindZetaZeroFree/Analysis/EntireFunctions/OrderOneFromLogarithmicGrowth.lean` supplies growth conversions, not factorization.  Searches of the project explicit-formula/Weil material did not find a theorem yielding the required logarithmic-derivative positivity directly.

A realistic estimate for this fallback is 1000--2000 lines if the product and Jensen APIs cooperate, and 2000--4000 lines if minimum-modulus or Poisson infrastructure must also be built.

## 4. Astra's original center-at-1 formula: errors

Let `Z_R = {ρ : ξ(ρ)=0, |ρ-1|≤R}`, with multiplicities `m_ρ`, and formally write

```
H_R(s) = ξ(s)/ξ(1) * ∏_{ρ∈Z_R} ((1-ρ)/(s-ρ))^{m_ρ}.
```

The initial proposal contained two genuine errors.

* On `|s-1|=2R`, the estimate is `|s-ρ| ≥ R ≥ |1-ρ|`, so each factor has modulus **at most 1**, not at least 1.  The corrected direction is useful for an upper bound.
* In general `(H_R'/H_R)(1) ≠ 0`.  Reflection symmetry is about `1/2`, and paired zero contributions at `s=1` are positive multiples of `1/(1/4+γ²)`, not zero.  Thus Schwarz's lemma cannot be applied at `1`.

There is also a domain issue if one tries to take a logarithm directly on the outer disk: zeros in the annulus `R < |ρ-1| < 2R` have not been removed.  The repaired argument avoids this by using the outer disk only for maximum modulus and taking the logarithm on the inner disk.

## 5. Repaired center-at-1 proof: recommended route

### 5.1 Finite cancellation and the outer bound

Define `Z_R` with the closed condition `|ρ-1|≤R`, and define `H_R` using actual analytic multiplicities.  The first essential theorem is that every apparent pole is removable, so `H_R` is entire.  Also `H_R(1)=1` and `H_R` has no zero on `|s-1|<R`; zeros on the boundary of the corresponding closed ball are included in the cancellation.

On `|s-1|=2R`, every finite factor has norm at most 1.  Hence

```
‖H_R(s)‖ ≤ ‖ξ(s)‖ / ‖ξ(1)‖.
```

Since `H_R` is entire, `Complex.norm_le_of_forall_mem_frontier_norm_le` transfers this bound to the closed outer disk.  In particular it holds on the inner disk where `H_R` is zero-free.

`CompletedXi.xi_orderOneBound`, with exponent `p = 1+ε`, gives an admissible real-part bound

```
A_R = 1 + log C + (2R+1)^p - log ‖ξ(1)‖,
Re log H_R(s) ≤ A_R,   |s-1|<R,
```

for all sufficiently large R.  Thus `A_R = O(R^p)`; taking `ε=1/2` gives `O(R^(3/2))`.  No asymptotic formula for the number of zeros is used.

### 5.2 Disk logarithm and Borel--Caratheodory

The open ball is simply connected.  `Complex.exists_continuousOn_eqOn_exp_comp` from `Mathlib/Analysis/Complex/BranchLogRoot.lean` gives a continuous `ℓ_R` with `exp(ℓ_R)=H_R` on the inner disk.  It is holomorphic because exp has a local holomorphic inverse at every value.  Subtracting the constant `ℓ_R(1)` normalizes `ℓ_R(1)=0` without changing `exp(ℓ_R)` up to the chosen branch convention; alternatively normalize the lift at the base point.

An equivalent implementation route is to take a primitive of `H_R'/H_R` using `DifferentiableOn.isExactOn_ball` in `Mathlib/Analysis/Complex/HasPrimitives.lean`, and normalize its exponential.  Either way, the required output is a holomorphic logarithm with `ℓ_R(1)=0`.

After translating the center to zero, `Complex.borelCaratheodory_zero` yields `‖ℓ_R‖=O(A_R)` on each fixed smaller fraction of the disk.  `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` from `Mathlib/Analysis/Complex/Liouville.lean` then gives

```
g_R := H_R'/H_R = O(A_R/R)
```

on a still smaller, fixed fraction of the disk.

### 5.3 The correct center for Schwarz

Under ERH, every zero has `Re ρ=1/2`, so reflection `ρ ↦ 1-ρ` is conjugation.  The finite zero set and its multiplicity function are invariant under this map.  Functional equation and finite-product rearrangement therefore give the exact identity

```
H_R(1-s) = H_R(s).
```

Moreover `H_R(1/2)≠0`.  Differentiating at `1/2` gives `H_R'(1/2)=0`, hence `g_R(1/2)=0`.  This argument includes central zeros automatically; no special cancellation calculation at a possible zero of `ξ(1/2)` is needed.

Apply `Complex.dist_le_div_mul_dist_of_mapsTo_ball` from `Mathlib/Analysis/Complex/Schwarz.lean` to `g_R`, centered at `1/2`.  For every fixed s, once R is large enough,

```
‖g_R(s)‖ = O_s(A_R/R²).
```

This direct use of Schwarz is slightly simpler than estimating `g_R'` and integrating along a segment.  At `p=3/2` the error is `O_s(R^(-1/2))`; even `A_R=O(R log R)` would give the sufficient `O_s(log R/R)`.

### 5.4 The zero-sum limit and positivity

At a fixed s with `Re s>1/2`, ERH makes ξ(s) nonzero.  The finite logarithmic-derivative identity, away from the finitely many removable points, is

```
g_R(s) = ξ'/ξ(s) - ∑_{ρ∈Z_R} m_ρ/(s-ρ).
```

Therefore the preceding limit is exactly

```
ξ_F'/ξ_F(s) = lim_{R→∞} ∑_{|ρ-1|≤R} m_ρ/(s-ρ).
```

Every summand has

```
Re (1/(s-ρ)) = (Re s - 1/2) / |s-ρ|² > 0.
```

Thus every finite partial sum has nonnegative real part, and so does its limit.  No pairing, rearrangement, or absolute-convergence theorem is needed for this conclusion.

For Y, use the same radius and a common finite index set (the H-zero set works, allowing zero K-multiplicity).  The entire completed quotient gives `m_K(ρ)≤m_H(ρ)`.  Subtract the two limit identities and use the nonnegative real parts of

```
(m_H(ρ)-m_K(ρ))/(s-ρ).
```

This avoids constructing a zero product for B itself.

### 5.5 Three-point inequality without infinite series

For real `σ>1/2`, put `z=σ-1/2` and `γ=Im ρ`.  Under ERH,

```
Re (m_ρ/(σ-ρ)) = m_ρ * z/(z²+γ²).
```

The central zero is just the case `γ=0`.  Hence each finite sum, after multiplication by z, is a finite sum of terms `m_ρ*z²/(z²+γ²)`.  `threePoint_zero_gap` applies term by term and by finite summation.  Taking the already-established limit at the three real points gives

```
S(1) ≤ (45/32) S(11/10) - (11/32) S(3/2).
```

This proof needs neither a concavity API nor an infinite absolutely convergent sum.

## 6. Concrete Lean acceptance interfaces

The finite zero set should be defined using the divisor/analytic order of the actual `completedXi`, not an axiomatized list.  A useful final interface is:

```
noncomputable def xiZeroPartialSum
    (F : Type) [Field F] [NumberField F] (R : ℝ) (s : ℂ) : ℂ := ...

 theorem tendsto_xiZeroPartialSum
    (hERH : CompletedXiERH F) {s : ℂ} (hs : 1 / 2 < s.re) :
    Tendsto (fun R : ℝ => xiZeroPartialSum F R s) atTop
      (𝓝 (xiLogDeriv F s))
```

The radius R above is real; the definition should use `dist ρ 1 ≤ R`.  From this single theorem the required wrappers are:

```
 theorem xiLogDeriv_re_nonneg_of_ERH ... :
    0 ≤ (xiLogDeriv F s).re

 theorem tendsto_xiZeroPartialSum_sub ... :
    Tendsto (...) atTop (𝓝 (xiLogDeriv H s - xiLogDeriv K s))

 theorem xiLogDeriv_sub_re_nonneg_of_ERH ... :
    0 ≤ (xiLogDeriv H s - xiLogDeriv K s).re

 theorem threePoint_xiLogDerivReal_of_ERH ... :
    xiLogDerivReal F 1 ≤
      (45/32) * xiLogDerivReal F (11/10) -
      (11/32) * xiLogDerivReal F (3/2)
```

Recommended implementation order:

1. finite divisor support and the definitions of `Z_R`, `m_ρ`, and `H_R`;
2. removability/entireness, nonvanishing on the inner disk, and `H_R(1)=1`;
3. reflection of the divisor and finite product, hence `g_R(1/2)=0`;
4. the finite `logDeriv H_R` identity;
5. outer maximum-modulus bound and `A_R` bookkeeping;
6. disk logarithm, Borel--Caratheodory, Cauchy, and Schwarz;
7. the zero-sum limit, positivity, subtraction, and finite three-point limit;
8. only then connect the scalar values to `GenerationAnalyticInput`.

Mathlib's `Mathlib/Analysis/Complex/CanonicalDecomposition.lean` and the finite-support divisor API can shorten steps 1--2, but they do not by themselves provide the particular normalized global `H_R` or its reflection.  Those are the main implementation risks.  A reasonable estimate is 800--1600 focused lines for steps 1--7, with a contingency up to roughly 2500 lines if removability and divisor rearrangement fight the API.  This is substantially less open-ended than the canonical-product route.

## 7. Current `HadamardTruncation.lean`: scope and limitations

The file `proof/RouteE/HadamardTruncation.lean` proves algebraic consequences of an explicitly supplied `PairedZeroLogDerivRepresentation`; it does **not** construct that representation from ERH.

Its public content is:

* `pairedZeroTerm` and `realPairedZeroTerm`;
* `PairedZeroLogDerivRepresentation`;
* `pairedZeroTerm_eq`, `re_pairedZeroTerm_nonneg`, and `re_centralTerm_nonneg`;
* `re_logDeriv_nonneg_of_pairedZero` and the more general `re_nonneg_of_pairedZero_eq`;
* `pairedZeroTerm_ofReal` and `pairedZeroTerm_sub`;
* `logDeriv_sub_eq_of_pairedZero`, giving the absolutely summable subtracted expansion under `m₀K≤m₀H` and `∀i, mK i≤mH i`;
* `re_logDeriv_sub_nonneg_of_pairedZero`;
* `threePoint_of_realZeroSum` and `threePoint_logDeriv_of_pairedZero`.

No theorem in this file has ERH as a hypothesis, and no theorem in it asserts that entireness, evenness, order-one growth, and imaginary-axis zeros imply a paired representation.  Consequently, using these results in `ZeroPositivity.lean` leaves the representation as a genuine remaining analytic assumption.

**Verification of the generic file.**  The direct two-thread command `lake env lean proof/RouteE/HadamardTruncation.lean` exits with code 0.  All 14 public declarations pass the project's `assert_axioms_only` check, with exactly `[propext, Classical.choice, Quot.sound]`.  A source scan finds no `sorry`, `admit`, or `native_decide`.  The subtraction constructor, its nonnegativity wrapper, and the centered three-point wrapper each have a local `set_option maxHeartbeats 800000 in`; there is no global heartbeat override.

`proof/RouteE/ZeroPositivity.lean` additionally proves zero location under `CompletedXiERH`, real-valuedness of the logarithmic derivative on the real axis, completed-quotient multiplicity comparisons, and transports the generic positivity/three-point conclusions to `completedXi`.  Its positivity and three-point theorems still take a paired representation (or a representation for the completed quotient B) as an explicit hypothesis.  Those hypotheses must not be reported as eliminated.

It was also checked by first compiling `HadamardTruncation.lean` directly to `.lake/build/lib/lean/RouteE/HadamardTruncation.olean` and then running `lake env lean proof/RouteE/ZeroPositivity.lean`; the combined command exited with code 0.  All of its printed axiom checks and `assert_axioms_only` checks contain only the same three standard axioms.  This verifies the conditional adapters, not the missing analytic representation.

The repaired finite-truncation route makes these older representation hypotheses unnecessary for final acceptance.  The generic algebraic file can remain as a proved auxiliary development, but it should not become a second large implementation dependency unless it is useful for testing the finite-route output.

## 8. Recommendation

**Go with the repaired center-at-1 finite-truncation proof, with Schwarz centered at `1/2`.**  It is mathematically valid, matches the existing `CompletedXi.xi_reflection` and `CompletedXi.xi_orderOneBound`, and has all of its principal complex-analytic ingredients in the locked Mathlib.

Do not implement the original Astra statement literally: its factor-modulus direction and `L_R'(1)=0` claim are false.  Do not start a general Hadamard factorization project unless the finite cancellation or reflection step proves unexpectedly resistant.  Until `tendsto_xiZeroPartialSum` is proved, Route E's analytic input remains open.
