# D3 bounded producer: exact dyadic small-prime fibre

## Result

`K28SmallDyadicFibre.lean` constructs two of the seventeen actual small-prime
class/decomposition inputs. It does **not** claim `g_S0 = 15` or `hg`.

* `thetaAddOneIdeal` and `thetaAddOnePrime` live in the genuine maximal order
  `NumberField.RingOfIntegers K28Cubic.K`. The prime contains `theta + 1` and
  lies over `(2)` by construction.
* `dyadicThetaPrime_ne_thetaAddOnePrime` distinguishes it from the previously
  verified `(2, theta)` prime using the exhibited residue roots.
* `primesOver_two_eq_dyadic_pair` proves that these two explicit ideals exhaust
  `(Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)`, using the independently
  checked cardinality-two theorem.
* `dyadicPair` and `dyadicRootRepresentative` make the `j1/j2` root convention a
  Lean statement. `dyadicRootRepresentative_mem` proves the appropriate
  containment for both indices; there is no positional GP ordering premise.
* `smallDyadicPair : Fin 2 → HeightOneSpectrum FactorIntegers` transports this
  family to the literal normalized-factor integers. It is injective and
  `smallDyadicPair_ncard_range` proves its range has cardinality two.
* `smallDyadicPair_source` recovers exactly the maximal-order root-indexed pair;
  `factorClassGroupEquiv_smallDyadicPair` gives the corresponding literal
  `classGroupMk` transport equation.
* `smallDyadicPair_range_subset_smallPlaces` uses the literal
  `Elkies28.LargeRamifiedFactorCover.smallPlaces`, not a new set alias.
* `smallDyadicPair_extendedHom_eq_one` gives both equations in the genuine
  ordinary-to-small class-group map
  `ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)`.

These are actual K28 arithmetic objects and their exact finite fibre and class
transport semantics. They supply the dyadic block (two rows) that the eventual
17-row `smallDual` realization can instantiate directly. No ordinary
presentation exactness, generation, hgen/hA, BDF, dim-W, or External assumption
is used.

The exact remaining D3 inputs are the other fifteen small root-indexed class
objects and a proved ordinary presentation exactness/complement argument. Only
after those are supplied can the already compiled rank-five matrix computation
give `g_S0 = 15`; this report makes no such deduction.

## Compilation and provenance

Fresh compilation of this new source, attempt 5:

```
BEGIN_UTC=2026-12-05T19:41:15Z
END_UTC=2026-12-05T19:41:25Z
WALL_SECONDS=10
EXIT=0
BASE_LEAN_PATH_ENTRIES=14
```

The base path was obtained by
`lake env printenv LEAN_PATH` in `.scratch/dk-sw-layer-36/source` under
`leanprover/lean4:v4.36.0`. Compilation ran serially with `-j1` under `flock 9`
on `.scratch/dk-sw-layer-36/compile.lock`, with private output
`out/K28SmallDyadicFibre.olean`.

This was a fresh compile of the new module, not a rebuild of the 67-module or
1351-module certificates. The following already independently accepted caches
were adopted, and are explicitly not claimed as newly replayed here:
`SmallLocalization-v1`, `K28RelationProducers-v1`, `LargeRamified-v1`, and the
accepted fixed-67 cache `review-real-sign-fixed-v2`.

The raw expanded signatures and axiom reports are in
`logs/K28SmallDyadicFibre.log`; real command, timestamps, exit code, wall time,
and source/artifact hashes are in `logs/K28SmallDyadicFibre.command.txt`.
All seven retained axiom reports contain only
`{propext, Classical.choice, Quot.sound}`.

Final hashes:

```
faba289a3e568e8ea3ccdb9d5da3061fc9aaf49da6a2a9122346eaeff69d92e7  K28SmallDyadicFibre.lean
1521698d18553864fc210fcf7b2750d37e5a317c783a7ab8b6b87f12e9888980  out/K28SmallDyadicFibre.olean
```

Attempts 1 and 2 failed (respectively three elaboration errors and an import
collision). Their logs were retained separately. Attempt 3 succeeded before the
injective/cardinality declarations were added; attempt 4 succeeded before the
literal class-transport equation was added; attempt 5 is the final source.
