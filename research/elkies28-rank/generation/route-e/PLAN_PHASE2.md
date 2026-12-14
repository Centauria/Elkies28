# Route E Phase-2 plan (after Astra's latest evaluation)

Status: prepared 2026-12-15 after Round 6 wrap-up. This document is a plan, not
a proof. Every unconditional claim must still be a compiled Lean theorem with
standard axioms only.

## 1. Goal priority

1. **First (unconditional rank):**
   `Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28`
   using `Elkies28.K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective`.
   On `main` (`e3fc753a`) all row relations, scalar and non-scalar, are already
   available. On this branch the missing independent input is **hgen**:
   `Function.Surjective (K28OrdinarySemanticCompat.ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)`.
   `hrows` must not be mixed into the proof of `hgen`.
2. **Second (stronger target):** full ordinary class group / integer generation,
   true class number, and presentation-level consequences. These are out of the
   critical path for rank 28.

## 2. The three parallel Route E workstreams

### E0 — real OpenAI ERH migration (must be a theorem, not a witness)

- Minimal closure of the five roots of `dedekindZeta_criticalLine`:
  **1016 OAI modules / 190421 lines**; only `OAI.*` and `Mathlib.*` imports.
  The upstream full `Main` closure is 1080 modules because 4 Artin modules
  (`Transcendence.Arith.Artin.{Complex,AnalyticContinuation,AnalyticLead,Rank}`)
  pull 53 additional Artin/CFT/FilterAverage modules.
- Our toolchain: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
  OpenAI pins Lean 4.34.1, Mathlib `d13f23b7...`.
- Scratch project (not committed): `erh-port/port`, using a path `require mathlib`
  and `lean_lib OAI`. Reuses root Mathlib oleans; no network needed.
- Status at wrap-up: 24/24 pure-Mathlib leaf modules compile unmodified; the
  40-module `Comparison.CriticalLine` closure compiles 40/40 after lifting three
  files / 11 patches (`erh-port/patches.diff`). `Main` build is in progress.
- Next:
  1. sparse-clone pinned OpenAI commit `0a7d702ba75db81ba09de7600adeefcd637588c1`
     for the missing Artin modules, with sha256 provenance;
  2. compile the full `Main` closure and verify
     `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`;
  3. bridge the ported theorem into this repository's isolated namespace and
     derive unconditional `P_ne_zero_of_re_gt_half` for `K28Cubic.K`,
     `classQuadraticH κ`, and `ℚ`;
  4. run `#print axioms` / `assert_axioms_only` (only `propext`,
     `Classical.choice`, `Quot.sound`); record all patches.

Acceptance: no `EntireERHWitness` hypothesis remains in the final route; the only
ERH input is the ported theorem.

### E1 — quadratic obstruction at arbitrary cutoff

- `proof/RouteE/QuadraticObstruction.lean` compiles; `QuadraticObstruction T`
  packages the nontrivial quadratic class character, `[H:K]=2`, total reality,
  unramified finite places, `|D_H|=|D_K|²`, `P_H=P_K L_χ`, the 31/32 zero-free
  input, von Mangoldt equality below `T`, and sum identities.
- `k28_twoSpan_or_quadraticObstruction (T : ℕ)` holds for arbitrary `T`.
- Remaining E1 task: keep the record aligned with the `GenerationAnalyticInput`
  fields after E2 is rewritten; no new class-field theory is needed.

### E2 — new analytic generation bound (708)

**Correction to Astra's original center-at-1 proposal.** The original text has
two errors: on `|s-1|=2R` the factors `((1-ρ)/(s-ρ))` have modulus **≤1**
(not ≥3), and `(H_R'/H_R)(1) ≠ 0` in general (reflection is about `1/2`).
Both are repairable, and the repaired center-at-1 route is the chosen one
(see `AUDIT_E22.md`):

- `H_R(s) = ξ_F(s)/ξ_F(1) * ∏_{|ρ-1|≤R} ((1-ρ)/(s-ρ))^{m_ρ}`.
- `H_R` extends to an entire function and is zero-free on `|s-1|≤R`; it is
  reflection-symmetric, hence `(H_R'/H_R)(1/2)=0`.
- On `|s-1|=2R`, each factor has modulus ≤1, so maximum modulus turns the
  outer ξ growth bound into `Re log H_R ≤ log M` on `|s-1|<R`.
- Borel–Carathéodory + Cauchy give `H_R'/H_R = O_s(A_R/R)` on fixed compact
  sets; Schwarz's lemma on a disk centered at `1/2` (using vanishing at `1/2`)
  improves this to `O_s(A_R/R²) → 0` since `A_R = O(R^{3/2})`.
- Hence for fixed `Re s > 1/2`:
  `X_F(s) = ξ_F'(s)/ξ_F(s) = lim_{R→∞} ∑_{|ρ-1|≤R} m_ρ/(s-ρ)`.
  Under ERH every zero has `Re ρ = 1/2`, so every summand has positive real
  part when `Re s > 1/2`; the limit is `≥0`.
- With the same truncation radius and `m_K(ρ) ≤ m_H(ρ)` from
  `completedXi H = completedXi K * B` (`B` entire), `Y = X_H - X_K` has
  `Re Y ≥ 0`.
- For real `s`, each zero contributes
  `Re(1/(s-ρ)) = z/(z²+γ²)` with `z=s-1/2`, `γ=Im ρ`; the finite-sum
  three-point inequality `threePoint_zero_gap` passes to the limit, giving
  `S(1) ≤ (45/32) S(11/10) - (11/32) S(3/2)`. No absolute convergence or
  ±γ pairing is needed first; the center zero is `γ=0`.

Next implementation steps (owner TBD after wrap-up):
1. finite zero set / multiplicity API for `completedXi F` on a disk, and
   `H_R` as an entire function (removable singularity at zeros);
2. reflection `H_R(1-s)=H_R(s)` and `(H_R'/H_R)(1/2)=0`;
3. maximum-modulus / BC / Schwarz estimate and the limit theorem
   (`tendsto_xiZeroPartialSum` is the proposed acceptance interface);
4. `Y` multiplicity comparison from `P_H=P_K L_χ` + gamma identity;
5. three-point inequality and construction of `GenerationAnalyticInput`;
6. eliminate `PairedZeroLogDerivRepresentation` from the final acceptance path
   (keep it only as a reusable sufficient interface);
7. separately discharge the remaining analytic debts:
   - `hS`: for `σ>1`, `xiLogDerivReal F σ = S logD (fieldQ F) σ`
     (Dirichlet identification of `-ζ'_F/ζ_F`);
   - summability of `fieldQ`, `rationalQ`, `Λ_K`, `Λ`;
   - analyticity of the cleared `Q` numerator, `Re Xf/Re Yf ≥ 0` on the half-plane,
     `B(1)=0`, and `X(1),Y(1)` real identifications.

Acceptance: `twoSpan_smallPrimeClasses_501264` from `K28Cubic.K` and `H` under
ERH (and then without ERH witnesses once E0 lands), with all remaining
hypotheses explicitly listed.

### E3 — real retained coverage of all `p < 501264`

- `RouteE.Coverage.PrimeSieve`, `PrimeBlock00..07`, `PrimeCompleteness` compile
  and pass axiom audit. `allPrimes : List ℕ` has 41643 entries (head 2, last
  501257); `mem_allPrimes_of_prime_lt` is unconditional. Missing Pratt
  certificates are not an obstacle for coverage.
- `RouteE.PrimeIdealRootBridge`, `RetainedPrefix`, `TreeMembership`,
  `CoveragePilot` compile; pilot covers p=23 (zero root), p=29 (one root,
  retained index 15), p=41 (three roots, indices 17/18/19), p=19681 (one root,
  retained index 2239), with `assert_axioms_only` clean.
- `RouteE.Cert.Core` (`PrimeCover`, `disc_at_root`, `euler_disc_of_root`),
  `TreeLift` (208 leaf membership lemmas), `CoverBase` (`Covered`),
  `Cover000` (97 primes, 98 roots, 13–15s) compile.
- Conventions: `no_root_of_frobenius` expects inverse `U` (p=23 uses
  `(11,19,21)`, not reduced remainder `(6,9,9)`); one-root Euler certificates
  use `root_unique_of_qdisc_euler`/`euler_of_powMod` for the residual quadratic
  discriminant `-3 t² - 4 A`; these helpers should move to a shared finite-field
  module.
- Next:
  1. special wrapper: identify the 9 special primes / 17 retained columns with
     the existing fibre exhaustions (`K28PrimeTwo`, `K28PrimeThree`,
     `K28PrimeFive`, `K28PrimeSeven`, `K28PrimeElevenThirteen`,
     `K28SpecialRow19`, `K28RepeatedRoots.Big48463`, etc.); do not assume all 17
     special columns are degree-one; only cover degree-one primes over special
     primes;
  2. generate the 446 root chunks + 2 special chunks (`Cover000..Cover445`,
     `CoverSpecial00/01`), 59 `BlockCover` modules, and `AllSmallPrimes`;
     expected ~85 MB Lean source, ~10–15s per 100-root chunk, ~15–20 min with
     8-way parallelism;
  3. deliver `allSmallPrimeCover` (the exact `hcover` argument of
     `GenerationWiring.lean`).

### E4 — final rank integration

- `proof/RouteE/GenerationWiring.lean` is written; it requires the olean of
  `K28OrdinaryRankGeneration` (background build still running at wrap-up).
- After E0/E2/E3:
  1. compile `GenerationWiring` and construct the analytic input from E2;
  2. eliminate `hK/hQ/hH` witnesses via E0;
  3. supply `hcover` from E3;
  4. supply `hrows` from the main branch's scalar + non-scalar aggregate
     (`ordinaryPi_A_allScalarRows` and
     `Elkies28.NonScalar.GeneratedAggregates.R000000R133640.ordinaryPiOn_0_133640`,
     combined as in line1's `K28OrdinaryAggregateBridge.lean`);
  5. conclude `rank_elkies28` and audit axioms.
- Integration into `main` will need care with `RawKummer`, `RawLocal`,
  `K28LargeRamifiedFactorCover`, old `RawRootAll` compatibility and
  `lakefile.toml`. Do not merge the huge non-scalar aggregate sources into this
  branch during E0–E3 development; only consume the accepted theorem at the end.

## 3. Current unresolved assumptions (must not be reported as done)

1. E0: `dedekindZeta_criticalLine` is not yet ported into this repository; only
   the scratch closure has compiled `Comparison.CriticalLine` (40/40), Main is
   still building.
2. E2: the finite-zero-sum theorem for `completedXi` is not yet in Lean; current
   positivity/three-point results require `PairedZeroLogDerivRepresentation`.
   `GenerationAnalyticInput` and `twoSpan_smallPrimeClasses_501264` still take an
   analytic-core constructor.
3. E2 auxiliary debts: Dirichlet identity `hS`, summability, cleared-numerator
   analyticity of `Q`, character unit-modulus input, and the `B(1)=0`/regular
   value identifications.
4. E3: only a 97-prime pilot is generated; full `p<501264` coverage and special
   wrappers remain.
5. E4: `hrows` is not on this branch yet; `GenerationWiring` not yet built
   against `K28OrdinaryRankGeneration`; no unconditional rank theorem on this
   branch yet.

## 4. What is actually proved at wrap-up (Round 6)

- `RouteE.CompletedXi`, `ExplicitConstants`, `ERHZeroFreeBridge` (conditional on
  `EntireERHWitness`), `QuadraticObstruction`, `ZeroPositivity`,
  `HadamardTruncation` (conditional on paired-zero representation),
  `GenerationTheorem` (conditional on `hcore`/ERH witnesses), `GenerationWiring`
  (source; build pending dependency).
- E3: `PrimeSieve`/`PrimeBlock00..07`/`PrimeCompleteness` (unconditional),
  `PrimeIdealRootBridge`/`RetainedPrefix`/`TreeMembership`/`CoveragePilot`
  (unconditional pilot theorems), `Cert/Core`/`TreeLift`/`CoverBase`/`Cover000`.
- All compiled modules report only `propext`, `Classical.choice`, `Quot.sound`;
  no `sorry`/`admit`/`native_decide` in the new sources.
