# Actual `sinZeta(a,1)` continuation and the closed classical dictionary

## Main result

`DirichletAbel.lean` proves, without any analytic input hypothesis,

```lean
lemma sinZeta_one_eq_sawtooth {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    HurwitzZeta.sinZeta (a : UnitAddCircle) 1 = ((π * (1 / 2 - a) : ℝ) : ℂ)
```

Thus, for every real `0 < a < 1`, the analytically continued sine zeta value is
`π * (1/2 - a)`.  This is the precise boundary theorem left open in R31.  It is
not inferred from the finite `floorDiff` identity and it does not assert that the
conditionally convergent sine series is unconditionally summable.

`ClassicalSinZetaJoin.lean` instantiates the independently checked d4/m4
`ClassicalDirichletZero.lean` interface with this theorem.  The following now
hold with **no `hsin` or other arithmetic/analytic hypothesis**:

```lean
theorem dirichlet_LFunction_apply_zero_of_odd (χ : DirichletCharacter ℂ N)
    (hχ : χ.Odd) :
    χ.LFunction 0 = -(∑ a : ZMod N, χ a * (a.val : ℂ)) / N

theorem sum_mul_floorDiff_eq_neg_two_mul_mul_LFunction_zero_unconditional
    (χ : DirichletCharacter ℂ N) (hχ : χ.Odd) (hc : c.Coprime N) :
    (∑ a : ZMod N, χ a * (floorDiff c (ofZMod N a) : ℂ)) =
      -2 * ((c : ℂ) - (χ c)⁻¹) * χ.LFunction 0
```

The latter two declarations are deliberately in a separate compatibility
module: the new continuation argument in `DirichletAbel.lean` does not import
or depend on the downstream Dirichlet normalization.

## The new analytic argument

Let `v` be a sequence in a complete real normed space and let
`A_N = ∑_{i<N} v_i`.  The file defines

```text
w_σ(i) = (i+1)^(-σ),
D_σ(i) = (w_σ(i) - w_σ(i+1)) • A_(i+1).
```

The proof has five steps.

1. **Uniform variation estimate.**  For `1 ≤ σ ≤ 2`, the mean value theorem
   applied to `x ↦ x^(-σ)` on `[i+1,i+2]` proves

   ```text
   ‖w_σ(i) - w_σ(i+1)‖ ≤ 2 (i+1)^(-2).
   ```

   The derivative bound uses `-σ-1 ≤ -2`; neither a finite-sum bound nor an
   unbounded factor in `N` or `σ` is hidden here.  If `‖A_N‖ ≤ B`, then
   `‖D_σ(i)‖ ≤ 2B (i+1)^(-2)`.  Consequently `D_σ` is summable uniformly for
   the dominated-convergence argument.

2. **Natural partial sums by Abel summation by parts.**  The exact identity is

   ```text
   ∑_{i<N} w_σ(i) • v_i
     = w_σ(N-1) • A_N + ∑_{i<N-1} D_σ(i).
   ```

   Since `w_σ(N) → 0` and `A_N` is bounded, the boundary term vanishes.  Hence
   the original *natural partial sums* tend to `∑' i, D_σ(i)` at every exponent
   in `[1,2]`, including `σ = 1`.  This statement is
   `tendsto_dirichlet_weighted_partial`; it is not an invalid `HasSum` claim at
   the endpoint.

3. **Right continuity.**  Tannery's dominated convergence theorem, with the
   summable majorant above, gives

   ```text
   Tendsto (fun σ => ∑' i, D_σ(i)) (𝓝[>] 1) (𝓝 (∑' i, D_1(i))).
   ```

4. **Sine coefficients.**  For `v_i = sin(2πa(i+1))`, a geometric-sum estimate
   gives an explicit uniform bound for the unweighted partial sums.  At real
   `1 < σ ≤ 2`, `sinZeta_real_eq_dirichletAbel` compares two limits of the same
   natural partial sums: Mathlib's absolutely convergent representation of
   `sinZeta` and the new Abel-by-parts representation.  The real `rpow` and
   complex `cpow` terms are identified explicitly.

5. **Continuation and sawtooth identification.**  `sinZeta` is continuous at
   `s = 1`.  Comparing its right limit with step 3 identifies its value with
   `∑'D_1`.  On the other hand, step 2 and the previously checked conditional
   sawtooth limit identify the same value with `π(1/2-a)`.  Uniqueness of limits
   proves the main equality.

The nonnegative/negative exponent conventions and all natural-to-real-to-complex
coercions are checked by Lean; none of the missing continuation, Bernoulli, or
`L`-value statements is used as an input to the core proof.

## Verification

Run `bash .ultramath/smx5n7aeg/m3/replay.sh` from the repository root.  The
script uses Lean 4.36.0 (`611c117b`), Lake's pinned `LEAN_PATH`, `-R` for each
source root, and the shared `compile.lock`.  It deletes only this member's
`replay-build/*.olean` and rebuilds from these actual source files:

* accepted `ClassicalAbelBoundary.lean` and `ClassicalSawtooth.lean`;
* accepted `ClassicalFloorDiff.lean`;
* d4/m4 `ClassicalDirichletZero.lean`;
* the new `DirichletAbel.lean` and `ClassicalSinZetaJoin.lean`.

The fresh replay completed successfully.  `Replay.log` ends with

```text
M3_REPLAY_OK: 27 standard-axiom reports; actual sinZeta boundary and unconditional Dirichlet/Jacobi join.
```

All 27 `#print axioms` reports are subsets of
`{propext, Classical.choice, Quot.sound}`.  In particular this includes
`sinZeta_one_eq_sawtooth` and both unconditional downstream theorems above.
The audit rejects `sorryAx`, errors, new axioms, `sorry`, `admit`, `opaque`,
`unsafe`, and `native_decide`.  `Toolchain.log` and `ReplaySources.sha256`
record the compiler and exact source hashes.

## Scope

This closes the R31 continuation edge and, jointly with d4, the classical odd
Dirichlet `L(χ,0)`/Jacobi boundary dictionary.  It does not by itself prove the
rational-cyclotomic Artin–Hecke identification, the final `T`-congruence, the
fully marked `NablaChangeOfPlaces` transport, full-dual Strong Brumer–Stark, or
`ERHLiteratureInputs.DKSWDyadicUnits`.  Those are separate arithmetic gaps and
are not smuggled into any declaration here.
