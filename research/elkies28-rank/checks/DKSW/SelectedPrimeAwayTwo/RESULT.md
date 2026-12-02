# Selected-prime Away(2) annihilation from R48 full-ray data

## Outcome

This direction supplies a new selected-prime arithmetic transport after R48.
A genuine square-presented covariant Fitting member on the **actual**
`DKSW.AwayTwo.Layer.fullRayClassRepresentation` now produces R40/R47's literal
Away-from-two tensor-zero `haw` on the selected fractional-ideal minus class.
The normalized version uses the same `DKSW.IntegralLift.normalizedIntegralLift`
in `hδ`, the covariant Fitting premise, and the selected-prime conclusion.

This is a producer of normalized `haw`, not a construction of the covariant
member or its square presentation, and not a proof of `DKSWDyadicUnits`.

## Mathematical transport

Let `M` be R48's full-ray module and let `θ : ℤ[G]`. Suppose

```lean
A : Matrix ι ι ℤ[G]
e : M ≃ₗ[ℤ[G]] ((ι → ℤ[G]) ⧸ LinearMap.range A.toLin')
hfit : algebraMap ℤ[G] R₂ θ ∈ New.Selmer.fitt R₂ (R₂ ⊗[ℤ[G]] M)
```

with the two tensor-finiteness instances displayed in the theorem. R48 gives
Away(2) annihilation of `θ • x` on the original full-ray minus quotient. The
new proof then performs the following steps without another dual/Fitting
claim:

1. The exact Away(2) scalar-extension kernel gives a power `2^N` annihilating
   the same integral minus class.
2. `fullRayClass_normImage_eq_starRange` and
   `fullRayClass_smul_eq_sum` retain the actual divisor-star correction and
   R48's signed `rayClassLift`/`rayClassSign` expansion.
3. A genuine smooth-unit principal correction is extracted:
   `2^N • Dθ = divD z + (a + ca)`, with `[ca] = c[a]` and the required
   congruences at the smoothing places.
4. The canonical `idealDivisorOffEquiv` pulls this relation back to fractional
   ideals. Two principal-ideal differences are retained: one identifies the
   group-ring action representative and one identifies conjugation with the
   divisor star. For the actual `selectedPrimeIdeal` `x`, the result is
   exactly
   `2^N • (θ • x) = z' + (1 + c) • a'`, with `z'` ray-principal.
5. The existing exact quotient-lift criterion turns this equation into a
   power-of-two annihilator of the selected two-stage minus class. Inverting
   two gives the literal Away(2) tensor-zero relation.

R48 internally transfers `θ` to `θ#` on the full dual and then obtains
annihilation by `θ` on the original module. The new transport starts at that
original-module conclusion and applies **no second involution**.

## New declarations

All are in `SelectedPrimeAwayTwo.lean`, namespace
`DKSW.SelectedPrimeAwayTwo`.

- `exists_two_pow_smooth_principal_correction_of_fullRayClass` — power-of-two
  smooth principal correction on the genuine full ray classes.
- `exists_two_pow_selectedPrime_correction_of_fullRayClass` — the same
  correction pulled back to the actual selected fractional ideal.
- `selectedPrime_one_tmul_eq_zero_of_fullRayClass` — the generic selected
  Away(2) tensor-zero relation.
- `selectedPrime_one_tmul_eq_zero_of_covariant_fitt_square` — the R48
  square-presented covariant Fitting specialization.
- `normalizedIntegralLift_one_tmul_awayTwo_of_covariant_fitt_square` — the
  literal normalized R40/R47 `haw`, with the normalized representative fixed
  throughout.

## Precise scope

- The square presentation, its tensor-finiteness instances, and the covariant
  full-ray Fitting member remain explicit inputs. This result does not produce
  them from generalized Ribet, Selmer, or one-real `AssembledModule` data.
- It does not use R38 annihilation and does not infer Fitting membership from
  annihilation. The only full-dual Fitting step is the accepted R48 theorem.
- It supplies no `h₂`; R47's one-real dyadic producer is unchanged.
- It supplies no unit or general DKSW theorem. The next consumer may combine
  this `haw` with R47's `h₂` and R40, retaining all their other hypotheses.
- No new identification with the raw `dkRayDualRepresentation` or
  `DK13LayerStatement` is claimed, and no full-dual/raw-class mismatch is
  hidden by an unproved equivalence.
- A combined four-clause unit wrapper is not included; the new result stops
  at the exact normalized selected-prime `haw` producer.

## Verification and dependency accounting

Run `./replay.sh` from this directory. The successful receipt is

```text
M4_SELECTED_PRIME_AWAY_TWO_REPLAY_OK: {'DyadicIntegralKernel': 4, 'AwayTwoIntegralKernel': 2, 'AwayTwoDuality': 5, 'AwayTwoGroupRing': 6, 'AwayTwoFitting': 3, 'LayerAwayTwo': 6, 'SelectedPrimeDyadic': 8, 'SelectedPrimeAwayTwo': 5, 'Inspect': 8} standard axioms only; R48 and R47 rebuilt; upstream caches reused as documented.
```

The replay rebuilt the six retained AwayTwo sources, all three R48 sources,
R47's `SelectedPrimeDyadic.lean`, the new module, and `Inspect.lean` into
`replay-build/build`. It checked expanded signatures and 47 axiom reports:
all contain only `propext`, `Classical.choice`, and `Quot.sound`. Candidate
source scans found no `sorry`, `admit`, custom axiom, `opaque`, `unsafe`, or
`native_decide`.

All compilations use Lean 4.36.0, `-R` on each source root, and flock on
`.scratch/dk-sw-layer-36/compile.lock`, with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`.

The remaining transitive R32/R40/ray-transport objects were **reused from the
accepted caches recorded by R47's `lean-path.txt`**, not rebuilt or presented
as new work. In particular these include R38's real-place transport, R40's
selected-prime producer and normalization modules, the normalized coefficient
ideal bridge, and the full-ray group-ring/principal-correction transports.
See `CACHE_ACCOUNTING.md` and `reused-cache-objects.sha256`. All R47 objects
actually placed first on the replay path, including `SelectedPrimeDyadic`,
were rebuilt in this directory.

Files:

- `SelectedPrimeAwayTwo.lean` — the five new proofs and their axiom reports;
- `Inspect.lean` — expanded principal signatures and further axiom reports;
- `replay.sh`, `replay.log`, `replay-build/logs/` — complete clean replay;
- `sources.sha256` — candidate and freshly rebuilt source hashes;
- `reused-cache-objects.sha256` — hashes of key explicitly reused cache objects;
- `artifacts.sha256` — final logs/result hashes.
