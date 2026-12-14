# E4: coverage and analytic generation wiring

## Scope

`proof/RouteE/GenerationWiring.lean` connects the E3 retained-prime coverage input,
the analytic BDF generation input at cutoff `501264`, and the existing ordinary
rank endpoint. It proves neither the analytic input nor the coverage or row-relation
inputs. It also does not assert integral surjectivity or exactness of the ordinary
row kernel.

`proof/RouteE/FinalGeneration.lean` then discharges the coverage input with the
proved theorem `RouteE.Coverage.allSmallPrimeCover`. Its analytic-core endpoints
still require the scalar input for every quadratic obstruction. Its ERH endpoints
instead require completed-xi ERH for the base field, the rational field, and every
selected quadratic field. Neither version proves those analytic hypotheses.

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

## Verification

The intended single-module check is

```powershell
$env:LEAN_NUM_THREADS = '2'
lake env lean proof/RouteE/GenerationWiring.lean
```

Every new theorem has an `assert_axioms_only` assertion in its Lean module.
`RouteE.GenerationSurjectivity`, `RouteE.FinalGeneration`, `RouteE.FinalRank`,
`RouteE.OAIERH` and `OAI.+` are registered in `K28Proof.globs` in
`lakefile.toml`.  `GenerationSurjectivity`, `FinalGeneration` and `OAIERH`
already have compiled `.olean`s (all declarations three-axiom clean);
`GenerationWiring` and `FinalRank` wait only for the root
`K28OrdinaryRankGeneration.olean`.
