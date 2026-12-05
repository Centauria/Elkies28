# D5: K28 quadratic-BDF prime-power arithmetic

## Proved producer

`K28BDFPrimePower.lean` proves the finite prime-power comparison required in the proof of BDF Theorem 2.1, specialized to the genuine `K28Cubic.K` quadratic obstruction at cutoff `200440`.

The central declaration is

```lean
Elkies28.BDFExact.k28_200440_bdfPrimePowerSum_of_quadraticClassObstructor
```

It takes exactly the data exported by the existing quadratic obstruction branch (`κ ^ 2 = 1`, `κ ≠ 1`, and triviality on prime classes of norm `< 200440`). It constructs a genuine modulus-one, nonprincipal ray character `χ` and proves

```lean
bdfRayPrimePowerSum K28Cubic.K χ 200440 =
  (bdfPrimePowerSum K28Cubic.K 200440 : ℂ)
```

Here `bdfPrimePowerSum` is the literal prime-power part of BDF equation (14), grouped by `n = N𝔭^m`:

```lean
2 * ∑ n ∈ Finset.range T,
  New.vonMangoldtK K n * (1 - Real.log n / Real.log T) / Real.sqrt n
```

The twisted sum uses the existing `New.vonMangoldtRay`, whose definition contains the actual `χ(𝔮)^j * log(𝔮.q)` terms. Thus the result includes the factor two, positive prime-power exponents, tent weights, and square-root norm factors. No replacement character or ideal model is introduced.

Two useful lower-level interfaces are also proved:

* `k28_vonMangoldtRay_eq_200440`: directly consumes the ray-obstructor prime evaluations and proves the equality for every individual `n < 200440`.
* `k28_200440_vonMangoldtRay_of_quadraticClassObstructor`: constructs `χ` and proves all those pointwise equalities.

The proof expands `New.vonMangoldtRay` and `New.vonMangoldtK`. On a term with `𝔮.q ^ j = n`, `j ≠ 0`, it identifies `Nat.log 𝔮.q n = j`, uses `𝔮.q ∣ n` and `n < T` to get `𝔮.q < T`, and rewrites the character factor to `1`. There is no analytic or numerical premise.

## Verification

Run `bash verify.sh` from this directory. It freshly compiles only `K28BDFPrimePower.lean` and the independent readback `Audit.lean`, serially under the prescribed lock using Lean `4.36.0` and the checked 14-entry pinned `LEAN_PATH`. Latest status:

```text
2026-12-05T19:39:21Z  K28BDFPrimePower  0  3 seconds
2026-12-05T19:39:27Z  Audit             0  6 seconds
```

Source SHA-256:

```text
104b2eb0e2341a38977b95a2230de0bb1d2c0edb0e39943a09e90c1744571b30
```

`verification/raw-axioms-and-signatures.log` contains expanded signatures and raw axiom reports for all six theorems. Every theorem depends only on `{propext, Classical.choice, Quot.sound}`. `verification/SHA256SUMS` records source, artifact, and log hashes. The accepted QuadraticBDF/BDF/core caches were adopted as dependencies and were **not** rebuilt in this run; their exact paths and key artifact hashes are recorded in `verification/environment.txt`. No `/opt` Lean or Mathlib entry was used.

## Exact remaining gap

This is not a class-generation theorem and does not prove `hg`. Still missing are:

1. the Lean proof of the Weil explicit-formula comparison and nonnegative critical-line zero sum for the selected quadratic character (the required real/critical-line analytic input); and
2. the exact positive numerical inequality `S(200440) > D(K)` for `K28Cubic.K`, including its archimedean constant, not just the prime-power sum defined here.

Only after those inputs can the present finite-sum identity complete the quadratic-BDF contradiction and yield generation modulo squares. No numerical margin is asserted by this file.
