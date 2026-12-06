# Scoped ordinary-generation report (m2)

## Outcome and non-claims

This is **not** the complete retained-column ordinary presentation.  It proves two new,
unconditional global components in the genuine group
`ClassGroup (NumberField.RingOfIntegers K28Cubic.K)`:

1. the residue-degree reduction can be stated as an equality of the actual
   `F2Duality.twoSpan` objects at every natural cutoff; and
2. degree-one prime ideals below the strict Minkowski cutoff generate the whole
   ordinary class group, hence also its mod-square quotient.

No theorem here constructs the literal `Fin 92638` prime family or `ordinaryPi`,
proves that the retained range generates, computes a class number, or proves any row
relation or integral-kernel equality.  The Minkowski cutoff is not replaced by
`200440`, and no BDF selector is presented as generation.

## Actual declarations

The source is `src/OrdinaryMinkowskiGeneration.lean`, namespace
`Elkies28.OrdinaryGeneration`.

### Arbitrary number field: Minkowski generation

```lean
minkowskiBound (K : Type*) [Field K] [NumberField K] : ℝ
minkowskiCutoff (K : Type*) [Field K] [NumberField K] : ℕ :=
  ⌊minkowskiBound K⌋₊ + 1

closure_smallPrimeClasses_minkowskiCutoff
    (K : Type*) [Field K] [NumberField K] :
  Subgroup.closure
    (BDFExact.smallPrimeClasses K (minkowskiCutoff K)) = ⊤
```

The bound is exactly the one used by
`NumberField.exists_ideal_in_class_of_norm_le` in the pinned Mathlib.  Given a
class, choose its integral-ideal representative `I` whose norm is at most the
Minkowski bound.  `ClassGroup.mk0_mem_closure_of_count_eq` reduces membership
of `[I]` to the support of `I`.  Every supporting prime divides `I`, so its
absolute norm divides that of `I`; thus its norm is strictly below
`⌊M⌋₊ + 1`.  This is a proof of full ordinary class generation, not just an
`F2` rank estimate.

### Actual K28: exact residue-degree reduction at every cutoff

```lean
k28_closure_smallPrimeClasses_eq_primeNorm (T : ℕ) :
  Subgroup.closure (BDFExact.smallPrimeClasses K28Cubic.K T) =
  Subgroup.closure
    (K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K T)

k28_twoSpan_smallPrimeClasses_eq_primeNorm (T : ℕ) :
  F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
    (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K T) =
  F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
    (Additive.ofMul ''
      K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K T)
```

Neither side of the second equality is assumed to be `⊤`.  The accepted cubic
coverage proof supplies one inclusion: norm-2 primes are inverse to actual
norm-prime cofactors and norm-3 primes are principal.  The other inclusion is
immediate because a prime norm is prime.  The new generic lemma
`twoSpan_image_ofMul_eq_of_closure` transports equality of multiplicative
closures through `Subgroup.toAddSubgroup_closure` and
`AddSubgroup.closure_union`; the “all doubles” term of `twoSpan` is identical
on both sides.

### Actual K28: unconditional generation at the Minkowski cutoff

```lean
k28_closure_primeNormSmall_minkowskiCutoff :
  Subgroup.closure
    (K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K
      (minkowskiCutoff K28Cubic.K)) = ⊤

k28_twoSpan_primeNormSmall_minkowskiCutoff :
  F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
    (Additive.ofMul ''
      K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K
        (minkowskiCutoff K28Cubic.K)) = ⊤
```

The first follows from Minkowski generation and the preceding closure equality.
The second uses the accepted `BDFExact.twoSpan_of_bdf_small_prime_generation`
with the Minkowski generation proof supplied explicitly as its premise; no BDF
or GRH premise is introduced.

## Exact remaining small-cutoff obstruction

The desired retained-factor-base conclusion cannot be inferred from these
facts.  After a separately verified semantic inclusion of every needed
prime-norm class below `200440` into the `Fin 92638` range, the remaining
mod-square generation input would still be equivalent, by the equality above,
to

```lean
F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
  (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 200440) = ⊤
```

The accepted BDF selector produces either this generation assertion or a
nonprincipal quadratic obstruction character.  The reviewed BDF proof writes
that character's zeros as `1/2 + iγ` and discards a nonnegative Fourier zero
sum.  The available `Re s > 31/32` nonvanishing result does not supply the
critical-line assertion, and the independently replayed positive numerical
inequality `S(200440)-D > 0` is not a Lean proof of the Weil/zero-sum step.
Minkowski generation at the enormous cutoff also does not shrink to `200440`.
These are the exact missing objects; no hypothesis `hgen`, `hBDF`, `hH`, ERH,
or nonvanishing assumption is added here to conceal them.

Integral kernel exactness is a further independent problem.  Nothing about
lattice saturation, odd Sylow components, or equality of the integral relation
submodule with `ker ordinaryPi` follows from this generation component.

## Fresh verification

Run `REPLAY_OUT=<new-private-directory> ./replay.sh` from this member directory.
The script uses `elan run leanprover/lean4:v4.36.0`, rejects `/opt` paths, checks
that the generated base `LEAN_PATH` has exactly 14 entries including vendored
class-field theory, and compiles `-j1` with a private `-o` under external
`flock 9` on the mandated compile lock.

- Lean: `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Fresh replay start/end: `2026-12-06T03:37:32Z` /
  `2026-12-06T03:42:51Z`; raw compiler rc `0`.
- All six original `#print axioms` reports in the final log contain only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Current source SHA-256:
  `20db25efa5df0af74772ab12a3da14adb41c5a5a1c35a723799bd20bdbdd3a7b`.
- Expanded signatures, raw axiom output:
  `verification/logs/replay.OrdinaryMinkowskiGeneration.log`.
- Environment and raw status: `verification/environment.txt`,
  `verification/status.tsv`, `verification/finished.txt`.
- Source/dependency hashes (stable files only):
  `verification/dependencies.sha256`.

The BDF and core olean files are adopted accepted dependency caches; only the
new `OrdinaryMinkowskiGeneration` source is claimed as freshly elaborated new
work.  Earlier failed debug probe logs are retained but are not evidence for
any final declaration.
