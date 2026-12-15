# E4: coverage and analytic generation wiring

## Scope

`proof/RouteE/GenerationWiring.lean` connects the E3 retained-prime coverage input,
the analytic BDF generation input at cutoff `501264`, and the existing ordinary
rank endpoint. It proves neither the analytic input nor the coverage or row-relation
inputs. It also does not assert integral surjectivity or exactness of the ordinary
row kernel.

`proof/RouteE/FinalGeneration.lean` discharges the coverage input with the
proved theorem `RouteE.Coverage.allSmallPrimeCover`. Its unconditional
surjectivity endpoint is in `proof/RouteE/OAIERH.lean`
(`hgen_routeE_unconditional`, `twoSpan_smallPrimeClasses_501264_unconditional`),
obtained by discharging the completed-xi ERH hypotheses with the ported OpenAI
theorem `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`.
`FinalGeneration` still exposes the parameterized versions taking `hcore` or
`hK`, `hQ`, `hH`; those are intermediate endpoints, not the milestone.

The new field `QuadraticObstruction.prime_eq_class` identifies every finite-prime
value with the embedded quadratic class character. The theorem
`QuadraticObstruction.real_chi` uses `κ² = 1` to prove that this value is real.
Consequently the explicit `hreal` argument of
`k28GenerationAnalyticInput_of_entireQuotient` is supplied by `O.real_chi`; the
canonical entire quotient supplies its own entire function, differentiability,
and gamma identity.

The analytic interface is deliberately the direct proposition

```lean
F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
  (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 501264) = ⊤
```

rather than a wrapper structure. Thus no analytic ERH consequence is hidden inside
an unproved definition.

## Explicit inputs

The final theorem has three independent hypotheses:

1. Complete ordinary row relations:

   ```lean
   hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0
   ```

   The existing rank endpoint spells the row as `FullData.A.row i`; these are
   definitionally the same matrix row.

2. E3 coverage of every degree-one prime below `501264` by a retained class:

   ```lean
   hcover : ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
     v.asIdeal.absNorm < 501264 → v.asIdeal.absNorm.Prime →
       ∃ j : Fin 92638,
         K28OrdinaryPresentation.ordinaryClass j =
           K28OrdinarySemanticCompat.ordinaryClassOfPrime v
   ```

3. Analytic generation of the full BDF factor base modulo squares at `501264`,
   displayed above as `hanalytic`.

## Compiled logical chain

1. `Elkies28.RouteE.smallPrimeClasses_subset_range_ordinaryClass_of_cover`
   converts `hcover` into

   ```lean
   Additive.ofMul ''
       K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K 501264 ⊆
     Set.range K28OrdinaryPresentation.ordinaryClass
   ```

   Here `K28OrdinarySemanticCompat.ordinaryClassOfPrime v` unfolds to
   `Additive.ofMul v.classGroupMk`. The produced family is definitionally
   `K28OrdinaryPresentation.ordinaryClass`, as also recorded by the existing
   `produced_ordinaryClass_eq_rankBridgeClass`.

2. `Elkies28.RouteE.twoSpan_eq_top_of_subset` is the generic monotonicity step.
   It uses `F2Duality.twoSpan_mono`; no character-wise reproof is needed.

3. `Elkies28.RouteE.twoSpan_range_ordinaryClass_eq_top_of_twoSpan_primeNorm`
   combines the subset with a prime-norm `twoSpan = ⊤` hypothesis.

4. `Elkies28.RouteE.hgen_of_cover_and_analytic` first rewrites full BDF generation
   to prime-norm generation with the existing unconditional equality
   `Elkies28.OrdinaryGeneration.k28_twoSpan_smallPrimeClasses_eq_primeNorm 501264`.
   It then applies
   `K28OrdinarySemanticCompat.produced_surjective_ordinaryPiModTwo_iff_twoSpan`
   to obtain

   ```lean
   Function.Surjective
     (K28OrdinarySemanticCompat.ordinaryPiModTwo
       K28OrdinaryPresentation.ordinaryPrime)
   ```

5. `Elkies28.RouteE.rank_elkies28_of_routeE_input` supplies this surjectivity and
   `hrows` to
   `Elkies28.K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective`,
   concluding

   ```lean
   Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28
   ```

6. In `FinalGeneration.lean`,
   `hgen_of_allSmallPrimeCover_and_twoSpan` specializes step 4 to the proved E3
   coverage theorem. `hgen_of_analytic` additionally applies
   `twoSpan_smallPrimeClasses_501264_of_analytic`.

7. `twoSpan_smallPrimeClasses_501264_of_ERH` constructs the analytic core using
   `k28GenerationAnalyticInput_of_entireQuotient` and `O.real_chi`. `hgen_of_ERH`
   composes that result with E3 coverage.

8. `rank_elkies28_of_routeE_analytic` and `rank_elkies28_of_routeE_ERH` use the
   row spelling `∀ i, ordinaryPi (FullData.A.row i) = 0` expected directly by the
   existing rank endpoint. Coverage is no longer an input to these final two
   theorems. The analytic-core version retains `hcore`; the ERH version retains
   exactly `hrows`, `hK`, `hQ`, and `hH`.

## Final assembly (unconditional rank 28)

The only remaining external input for the unconditional rank theorem is the
non-scalar ordinary prefix `OrdinaryPiOn 0 133640` (built by the separate
line1 session in `NonScalar.GeneratedAggregates.R000000R133640`).  The planned
terminal module `proof/RouteE/FinalAssembly.lean` imports
`NonScalar.OrdinaryPiOn` and `NonScalar.GeneratedAggregates.R000000R133640`,
instantiates `ordinaryPiOn_0_133640`, and feeds it to
`Elkies28.RouteE.rank_elkies28_of_prefix`:

```lean
theorem rank_elkies28 :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  rank_elkies28_of_prefix
    (fun i hi => ordinaryPiOn_0_133640 i (Nat.zero_le i.val) hi)
```

The scalar tail is supplied inside `ordinaryRows_of_prefix` by
`Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows`.  The non-scalar
aggregate `R000000R133640` is kernel-built by the line1 Lake build (1336
batches plus generated aggregates); importing its `.olean`s into this branch
requires no merge of the 5 GB source tree, and no part of `hgen` depends on
`hrows`.

## Verification

Every new theorem has an `assert_axioms_only` assertion in its Lean module.
`RouteE.GenerationSurjectivity`, `RouteE.FinalGeneration`, `RouteE.FinalRank`,
`RouteE.OAIERH` and `OAI.+` are registered in `K28Proof.globs` in
`lakefile.toml`.

Official Lake builds completed from clean route-trace state:

- `lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Main` — exit 0,
  20409 jobs;
- `lake build RouteE.OAIERH` — exit 0, 36707 jobs, all six OAIERH theorems
  three-axiom clean (`hgen_routeE_unconditional`,
  `twoSpan_smallPrimeClasses_501264_unconditional`, `entireERHWitness_of_oai`,
  and the three `completedXiERH_*_of_oai` specializations);
- `lake build K28OrdinaryRankGeneration` — exit 0, 24677 jobs;
- `lake build K28ScalarAllIntervals` — exit 0, 21487 jobs;
- `lake build RouteE.FinalRank` — exit 0, 39993 jobs, 44 s; the five
  `FinalRank` declarations and `rank_elkies28_of_routeE_input` are all
  three-axiom clean.

The row input in `GenerationWiring`/`FinalRank` is spelled
`FullData.A.row i`, definitionally the same matrix row as `FullData.A i`; using
the same spelling as `K28OrdinaryRankGeneration` avoids expensive matrix-row
unification inside the rank endpoint.

## Cross-repository search path for the final assembly

`proof/RouteE/FinalAssembly.lean` (not yet registered in `lakefile.toml` until
its olean exists) imports `RouteE.FinalRank`, `NonScalar.OrdinaryPiOn`, and
`NonScalar.GeneratedAggregates.R000000R133640`, and proves

```lean
theorem rank_elkies28 :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  rank_elkies28_of_prefix
    (fun i hi => ordinaryPiOn_0_133640 i (Nat.zero_le i.val) hi)
```

Compatibility audit (`routee_root_compat.py`, `routee_root_oleans.py`):

- 9243 root modules are in the import closure of `proof/RouteE`;
- 9242 sources are byte-identical (CRLF-normalised) between line1 and line2;
  the only difference is `K28LargeRamifiedFactorCover` (a proof-body `rw`
  change; statement unchanged);
- 9240 of those modules have oleans in both repositories; 3 exist only in
  line2 (`K28BDFPrimePower`, `K28BDFQuadraticSelector`,
  `K28BDFQuadraticZeroFree`; sources identical in line1, just not yet built).

Lean resolves a module namespace in the first search root that has its
directory, so the working mixed search path puts this repository first and the
line1 build directory last.  `lake env` sets
`LEAN_PATH = <this repo build dir>;...;<inherited LEAN_PATH>`, so setting
`$env:LEAN_PATH` to the line1 build directory gives exactly:

```
<this repo base LEAN_PATH>;  <line1>/.lake/build/lib/lean
```

`RouteE.*`, `K28*`, `RawRoot` and the three BDF modules resolve from this
repository; `NonScalar.*` (absent here) falls through to line1.  The only
staging needed is copying 314 `RawRoot` oleans (5.3 GB, sources identical in
both repositories) that this repository's build does not contain;
`compile_final_assembly.ps1` does that once and then runs
`lake env lean -M 49152 -j 1 -o ... proof/RouteE/FinalAssembly.lean`.

A probe importing `RouteE.FinalRank` and `NonScalar.OrdinaryPiOn` in this
environment compiled exit 0 (46 s, three-axiom clean).  The NonScalar closure
audit (`nonscalar_root_compat.py`) traverses 2980 NonScalar modules and 1250
root modules; 1248 root sources are identical between the repositories and the
two differences (`RawKummer`, `RawLocal`) are import lines only, so mixing the
line1 NonScalar oleans with this repository's root oleans is
statement-compatible.  Copying the NonScalar build artifacts (70+ GB of oleans
at completion, on a D: drive with ~45 GB free) into this repository is not
feasible, so plain `lake env lean` needs the inherited `LEAN_PATH` suffix and
`lake build RouteE.FinalAssembly` is not available; the compiled olean and the
audit sheet are produced by `compile_final_assembly.ps1` and
`FinalAssembly_check.lean`.  The script reports `MISSING` until
`R000000R133640.olean` exists.

The line1 repository additionally contains the terminal chain
`K28OrdinaryFinalConsumer` + `K28RouteEUnconditionalRank`, whose theorem
`rank_elkies28` consumes `Elkies28.RouteE.hgen_routeE_unconditional`; the same
`R000000R133640.olean` unblocks both repositories' final theorem.
