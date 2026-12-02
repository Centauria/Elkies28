# Task 6: the smoothing congruence after CM norm descent

## Outcome and scope

This directory contains a compiled continuation of the accepted classical
cyclotomic endpoint and `NormDescent`.  Its main new theorem is

```
New.OddPart.exists_cyclotomic_smoothed_unit_norm_descent_with_congruence
```

It returns the **same actual rational-cyclotomic smoothed unit** as the old
endpoint, descended by `Algebra.norm k` to every CM intermediate field `k`,
with the three old norm-descent clauses and the previously missing literal
principal-unit congruence at every finite place of `k` above `q`.

This closes the after-norm smoothing obstacle identified in R59.  It does not
prove classical Brumer--Stark, general DKSW, ERH, an Elkies rank statement, or
a class-group annihilator.  No result from the open/unmerged Mathlib PR 46022
is used.

## 1. General norm congruence

The central reusable theorem is

```
New.OddPart.NormDescent.valuation_norm_sub_one_lt_one
```

For number fields `L/K` with `[IsGalois K L]`, a finite place `v` of `K`, and
`u : L`, its input is exactly

```
∀ w : FinPlace L, w.below K = v → w.valuation L (u - 1) < 1
```

and its output is

```
v.valuation K (Algebra.norm K u - 1) < 1.
```

There is no unramified, inert-free, or complete-splitting hypothesis.  In
particular, this is **not** an assertion about `Algebra.norm K (u - 1)`:
`N(u) - 1` and `N(u - 1)` are kept distinct throughout.

The proof has four compiled steps.

1. `valuation_prod_sub_one_lt_one` proves that principal units at an arbitrary
   valuation are closed under finite products.  The induction step uses
   `ab - 1 = (a - 1)b + (b - 1)` and `ν(b) = 1` when `ν(b - 1) < 1`.
2. `valuation_algebraMap_norm_sub_one_lt_one` rewrites the image of the norm
   using Mathlib's `Algebra.norm_eq_prod_automorphisms`.  At a fixed place
   `w`, the congruence for the conjugate `σ u` follows by applying the pinned
   `SemiLocal.valuation_smul` at `σ⁻¹ • w`; it is not assumed that `w` itself
   is Galois invariant.
3. `nonempty_placesOver` chooses a place above `v` using the standard
   `Ideal.nonempty_primesOver` instance and the existing `placesOverEquiv`.
   This introduces no splitting assumption.
4. The pinned formula `HeightOneSpectrum.valuation_liesOver` gives
   `v(x)^e = w(algebraMap K L x)` with positive ramification index `e`.
   Since `x^e < 1 ↔ x < 1`, the product congruence in `L` restricts to the
   required congruence in `K`, including ramified fibres.

## 2. Application to the actual constructed unit

The hypotheses are unchanged from the accepted endpoint:

* `M ≠ 1`, `NeZero M`, `NeZero q`, prime `p` and prime `q`;
* one closure place `B` over `ratPlace p`;
* `p ≡ 1 [MOD q*M]`;
* `c.Coprime q`, `q.Coprime M`, and `c.Coprime M`.

For every `k : IntermediateField ℚ (rationalCyclotomicField M)` with
`[IsCMField k]`, write `u_k = Units.map (Algebra.norm k) u`.  The theorem
proves, on this one `u_k`:

1. every complex embedding has norm one on `u_k`;
2. at every finite place `v` of `k`, its additive normalized order is the old
   exact inertia-weighted fibre sum;
3. if `v.below ℚ ≠ ratPlace p`, then `u_k` has valuation one at `v`;
4. **new:** if `v.below ℚ = ratPlace q`, then
   `v.valuation k ((u_k : k) - 1) < 1`.

The first clause uses `NormDescent.complexNorm_algebraNorm_eq_one`; the second
uses `neg_log_valuation_norm_eq_sum_inertiaDeg`; the third uses
`valuation_norm_eq_prod_pow_inertiaDeg` and the original off-`p` valuation.
The fourth invokes the new general theorem and the original endpoint's
`u - 1` congruence at every place over `q`.  Galoisness of the top cyclotomic
extension over `k` comes from `IsGalois.tower_top_of_isGalois`; there is no
assumption that an arbitrary prescribed `k` is Galois over `ℚ`.

## 3. Exact remaining arithmetic boundary

The fourth clause is the smoothing condition in DKSW Theorem 1.1, but the
other output clauses still have to be assembled on prescribed CM fields.

### Character roster and conductor/depletion

For every character of the subfield and its inflation, the old full-cyclotomic
inverse-orbit sum must be identified with the `k`-based sum for `N(u)`.  This
requires the actual Frobenius restriction/inflation relation, fibre inertia
weights, and comparison of modulus-`M` depletion with the primitive conductor
and independent `q` Euler factor.  The new congruence does not prove any of
those analytic equalities.

### Integral normalizer

The old reading retains

```
A(ψ) = 2 * χ(q)⁻¹ * (c - χ(c)⁻¹).
```

R59 proves its nonvanishing when `c ≠ 1` (with the retained coprimality
assumptions).  Nonvanishing only permits division over a suitable scalar ring.
What remains is a genuine group-ring/Stickelberger argument that absorbs
`A(ψ)`, simultaneously with the conductor/depletion factors, into the exact
integral normalizer for the descended Brumer--Stark element, with the old
inverse-orbit signs and the factor `2` intact.  No such integral element or
annihilation statement is assumed or produced here.  In particular, this
component does not divide by `A(ψ)` and call the result integral.

Thus the remaining full classical endpoint is still open; the achieved domain
goal is the general after-norm local congruence and its application to the
actual unit.

## 4. Replay and provenance

Run `bash replay.sh` from this directory.  The successful `Replay.log` receipt
is

```
M6_CONGRUENCE_REPLAY_OK: implementation + inspector rebuilt; 5 standard-only axiom reports; 5 expanded signatures; elapsed_ms=7397
```

Individual rebuild timings were 3704 ms for `CyclotomicNormCongruence` and
2652 ms for `Inspect`.  The replay:

* checks the accepted old endpoint and `NormDescent` receipts, source hashes,
  dependency source hashes, and dependency object hashes;
* rebuilds only `CyclotomicNormCongruence.lean` and `Inspect.lean` from source
  under Lean 4.36.0, Mathlib `fc4f59e5`, and the shared compile lock;
* checks all five axiom reports against exactly `propext`,
  `Classical.choice`, and `Quot.sound`;
* checks for `sorry`, `admit`, `native_decide`, custom axioms, `opaque`,
  `unsafe`, errors, and `sorryAx`;
* prints the five expanded signatures;
* records source and object hashes and actual toolchain/revisions.

The accepted canonical `NormDescent` source and its frozen coordinator review
differ only by trailing whitespace; `diff -Z -q` verifies this on replay.
Their compiled objects are incrementally reused after receipt/hash checks.
No upstream or whole-library rebuild is represented as part of this 7.397 s
replay.

Principal hashes: see `NewResults.sha256`, `DependencyObjects.sha256`, and
`DependencySources.sha256`.  The implementation hash is
`fbc2d7277289ef2fd60da66da6e46f60b5b7171713c19f5de827fbd2bd075afc`.
