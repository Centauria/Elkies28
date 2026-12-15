# Route E: ERH and ordinary generation

This log records kernel-checked progress separately from mathematical proposals and
external explorations. A statement is marked **proved** only after its actual Lean
module compiles and `assert_axioms_only` accepts it.

## Reproducible baseline

- Repository: `D:\Spaces\Lean\Elkies28-line2`
- Branch: `local/k28-erh-generation`
- Baseline: `fdb912bd5b829e0dece8cf71014fb91c3a0f447d`
  (`origin/local/k28-localized-mod2`)
- Initial `git status --short --branch`: clean; no other worktree uses this branch.
- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.
- OpenAI reference under audit: `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`.

Build commands for individual modules use the existing Lake environment, for example:

```powershell
$env:LEAN_NUM_THREADS = '8'
lake env lean proof/RouteE/PhragmenLindelofExponentialGap.lean
lake build RouteE.PhragmenLindelofExponentialGap
```

No full-repository clean build or dependency update is part of this route.
`LAKE_JOBS` is not a concurrency control for this Lake version. Before every build,
check existing compute processes, total CPU use, and free memory; do not start a
build when those checks show that it would impede other work.
On 2026-12-14 the `LEAN_NUM_THREADS=2` setting was observed to leave exactly two
active Lean compiler children and about 10% total CPU use. Earlier unbounded
builds were manually stopped by the user and are not counted as Lean failures.
After the initial dependency closure was built, the user explicitly requested an
8-thread retry; the completed target builds below use `LEAN_NUM_THREADS=8` on a
32-logical-processor machine.

## Existing interfaces verified by source inspection

- `proof/K28OrdinaryRankGeneration.lean:133-139` has the original-object theorem
  `Elkies28.K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective`,
  with the two independent inputs `hrows` and `hgen` intact.
- `proof/AnalyticInterface.lean:125-160` proves `ElkiesAnalyticInterface.P_analytic`
  and `ElkiesAnalyticInterface.P_series` for the existing entire pole-removed Hecke
  continuation. `P_series` gives `P F s = (s - 1) * NumberField.dedekindZeta F s`
  when `1 < s.re`.
- `proof/Lib/Analytic/HeckeHalfPlane.lean:493-499` proves
  `New.entireRayHeckeL_ne_zero_of_re_gt`, including `s = 1`, for `31 / 32 < s.re`.
- `proof/K28QuadraticReflectedZeroFree.lean` supplies only the old reflected strip;
  it is not an ERH proof and will not be presented as one.

These are source inspections, not a new Route E build result.

## Mathematical review of the proposed 708 bound

The following arithmetic checks are preliminary mathematical review, not Lean proofs:

- The concavity interpolation at `u = 1/4, 9/25, 1` formally gives
  `S(1) ≤ (45/32) S(11/10) - (11/32) S(3/2)`.
- The stated estimates imply `S(1) < 350` from `log |D_K| < 317`.
- At `a = 175`, `(1/a + 2/a^2) * 350^2 = 708` exactly.
- The numerator of `Q` simplifies to
  `(1-B^2)/(a+X)/(a+Y) + B * (1/(a+X) - 1/(a+Y))`;
  this supports the proposed `1/a + 2/a^2` bound if the real-part and Cayley
  estimates are proved.

Still under independent audit: the completed-xi removable extensions at `0,1`;
the logarithmic-derivative zero representation and concavity (the elementary
`s(s-1)` and gamma terms cannot simply be discarded); zero-multiplicity comparison;
all Phragmen–Lindelöf hypotheses; and the Dirichlet-tail bound. No generation bound
is yet claimed.

The independent formula audit found no contradiction in the final arithmetic, but
requires the following repairs/precisions:

- The result is `sqrt(T) < 708`, equivalently `T < 501264`; `708` is not itself
  the prime-norm cutoff.
- Apply the even, order-at-most-one Hadamard argument to the ratio
  `xi_H / xi_K` itself, including possible central zeros; a casual subtraction of
  two zero lists is not a sufficient formal interface.
- The three-point inequality can be summed from the exact per-zero identity
  `h_c(9/25) - (64/75) h_c(1/4) - (11/75) h_c(1)
    = 176*c / (25*(1+c)*(1+4*c)*(9+25*c)) ≥ 0`
  for `h_c(u) = u/(u+c)`, avoiding a general concavity API.
- For the Dirichlet tail use `|a_n-b_n| ≤ 2*a_n ≤ 6*Λ(n)`, not `q_H`, to control
  `|q_K-q_chi|`. A sufficient bound at real `σ ≥ 2` is
  `|Q(σ)| ≤ (6*q_Q(2)*T^2/a^2) * T^(-σ)`.

## Work queue and debt

| Component | State | Unpaid assumptions / next concrete action |
|---|---|---|
| E0 OpenAI ERH migration | Static closure audited | The five Dedekind proof roots have 1,016 OAI modules / 190,421 lines, excluding the 64 Main-only wrappers. OAI uses Lean 4.34.1 and Mathlib d13f23b; no ERH theorem has been imported or rebuilt here. |
| E1 quadratic obstruction | Arbitrary-cutoff and discriminant transport checked | Integrate the independently checked field, ramification, discriminant, factorization and coefficient interfaces into one obstruction record. |
| E2 complex analysis | PL and three-point lemmas checked | Connect `poleCleared` to the completed Dedekind xi and prove the zero/logarithmic-derivative representation. |
| E3 retained coverage | Real pilot interfaces identified | Start with p=29, then 23/41/17; a root-product congruence alone is not ideal or retained coverage. |
| E4 mod-two surjectivity | Not proved | Combine E0–E3; do not conflate mod-two generation with integral generation. |
| Final rank theorem | Conditional endpoint exists | Supply unconditional `hgen` and independently built complete `hrows`. |

## Kernel-checked milestones

### 1. Generic exponential-gap Phragmen–Lindelöf lemma

- Module: `proof/RouteE/PhragmenLindelofExponentialGap.lean`
- Theorem:
  `Elkies28.RouteE.exp_mul_norm_le_of_right_half_plane`
- Signature (named hypotheses omitted here only for readability):

```lean
(Q : ℂ → ℂ) (b ell M : ℝ) →
DiffContOnCl ℂ Q {s : ℂ | b < s.re} →
(∀ s : ℂ, b ≤ s.re → ‖Q s‖ ≤ M) →
IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ =>
  ‖Complex.exp ((x : ℂ) * (ell : ℂ)) * Q ((b : ℂ) + (x : ℂ))‖) →
∀ {z : ℂ}, 0 ≤ z.re →
  Real.exp (z.re * ell) * ‖Q ((b : ℂ) + z)‖ ≤ M
```

- Actual command: `lake build RouteE.PhragmenLindelofExponentialGap`
- Result: success; `assert_axioms_only` reported exactly
  `[propext, Classical.choice, Quot.sound]`.
- Open inputs are deliberately explicit: regularity and a uniform bound for `Q`
  on the translated half-plane, and eventual boundedness on the weighted real
  axis. This theorem does not claim those analytic inputs for the K28 `Q` yet.

### 2. Arbitrary-cutoff obstruction and quadratic discriminant

Parameterized source versions have been added in the three existing BDF modules:

- `Elkies28.BDFExact.k28_twoSpan_or_quadraticClassCharacter (T : ℕ)`
- `Elkies28.BDFExact.k28_twoSpan_or_rayClassObstructor (T : ℕ)`
- `Elkies28.BDFExact.k28_twoSpan_or_zeroFreeRayClassObstructor (T : ℕ)`
- `Elkies28.BDFExact.k28_vonMangoldtRay_eq_of_small (T : ℕ)`
- `Elkies28.BDFExact.k28_vonMangoldtRay_of_quadraticClassObstructor (T : ℕ)`
- `Elkies28.BDFExact.k28_bdfRayPrimePowerSum_eq_of_small (T : ℕ)`
- `Elkies28.BDFExact.k28_bdfPrimePowerSum_of_quadraticClassObstructor (T : ℕ)`

The old `200440` names remain as specializations. The formal Lake builds of all
three modules succeeded, and their new arbitrary-cutoff assertions pass
`assert_axioms_only` with exactly the three permitted axioms. The selector was
committed separately as `cafc8878`.

The following two modules also passed their formal Lake builds:

- `proof/RouteE/RootProductCoverage.lean`: evaluates
  `h ∣ R - U*(X^p-X)` at a root and proves membership in the explicit root list.
  `eval_rootProduct`, `eval_rootProduct_eq_zero_of_certificate`, and
  `mem_roots_of_certificate` all pass `assert_axioms_only` with exactly the three
  permitted axioms. This is a polynomial/root-list certificate interface, not
  yet retained prime-ideal coverage.
- `proof/RouteE/QuadraticDiscriminant.lean` proves, for an arbitrary embedded
  number field and ordinary quadratic class character:
  - `K28Backward.galoisQZOfClassCharacter_inertia_of_isPlaceOver`;
  - `K28Backward.classQuadraticH_ramificationIdx_eq_one`;
  - `K28Backward.differentIdeal_classQuadraticH`;
  - `K28Backward.natAbs_discr_classQuadraticH`, with conclusion
    `(NumberField.discr (classQuadraticH κ)).natAbs =
      (NumberField.discr K).natAbs ^ 2` for nontrivial `κ` of order two.
  All four pass `assert_axioms_only` with exactly the three permitted axioms.

### 3. Exact three-point inequality

- Module: `proof/RouteE/ThreePointConcavity.lean`
- Theorem: `Elkies28.RouteE.threePoint_zero_gap (c : ℝ) (hc : 0 ≤ c)`
- Actual commands: `lake env lean proof/RouteE/ThreePointConcavity.lean` and
  `LEAN_NUM_THREADS=2 lake build RouteE.ThreePointConcavity`.
- Result: success; `assert_axioms_only` reported exactly
  `[propext, Classical.choice, Quot.sound]`.
- Scope: this proves only the explicit rational-function gap for one
  `u ↦ u/(u+c)` zero contribution. It does not yet prove the xi zero sum or its
  convergence.

### 4. Cayley and exact Q bounds

Both direct elaboration and the formal Lake build of
`proof/RouteE/CayleyHalfPlane.lean` succeeded, with exactly the three permitted
axioms for all seven assertions:

- `Elkies28.RouteE.norm_cayley_le_one`;
- `Elkies28.RouteE.norm_sub_one_div_self_le_one` for `B(s)=(s-1)/s` on
  `1/2 ≤ Re s`;
- `Elkies28.RouteE.sub_one_div_self_mul_poleTerm`, the cleared identity
  `B*P0=1-B²` away from `0,1`;
- `Elkies28.RouteE.norm_inv_add_sub_inv_add_le` (diameter at most `1/a`);
- `Elkies28.RouteE.norm_inv_add_le`;
- `Elkies28.RouteE.qCayley_eq_expanded`;
- `Elkies28.RouteE.norm_qCayley_le`, giving the exact numerator the bound
  `1/a + 2/a²` from `‖B‖ ≤ 1` and nonnegative real parts of `x,y`.

The formal Lake build of `proof/RouteE/ExponentialGapQ.lean` also succeeded;
`Elkies28.RouteE.exp_mul_norm_qCayley_le` passes `assert_axioms_only`. Its
holomorphicity, nonnegative-real-part and weighted-real-axis hypotheses remain
explicit inputs, not proved properties of the number-theoretic Q.

## Focused source-audit results

- The existing entire pole clearing is
  `WeakFEPair.poleCleared` in
  `proof/DedekindZetaZeroFree/HarmonicAnalysis/Mellin/WeakPairPoleClearing.lean`;
  `poleCleared_differentiable` and `poleCleared_eq` are already proved. The
  completed-zeta identification is in `proof/Lib/Analytic/AbelianDedekindZeta.lean`,
  and the order-one growth wrapper is
  `WeakFEPair.orderOneBound_poleClear`. A global infinite Hadamard product and the
  local-uniform logarithmic-derivative sum remain unpaid.
- For E3, `K28R000.datum000` gives the real p=29 translated root `9`, raw column
  `15`. The desired first end-to-end statement is uniqueness of any degree-one
  prime over 29 as `ordinaryPrime 15`. It still requires Kummer–Dedekind transport,
  the root-product certificate, raw-tree membership, and the checked `keep` index.
  Special p=17 must use the existing delta model, not a theta exponent hypothesis.
- The OpenAI reference closure list and hash were produced externally for
  `0a7d702ba75db81ba09de7600adeefcd637588c1`. They are migration input, not a Lean
  verification in this repository.

No `sorry`, new axiom, `native_decide`, external oracle result, or Prop-wrapped
unproved conclusion is accepted as a deliverable.

## Round 4 status (December 14, 23:50)

### Newly compiled and audited in this round

- `proof/RouteE/CompletedXi.lean`: genuine pole-removed completed xi
  `completedXi F` (entire, equals `(s-1) ζ_F` on `Re > 1`, nonzero at `0,1`,
  reflection and totally-real identities, order-one growth, real-valuedness on
  the real axis). Compiled; `assert_axioms_only` passes.
- `proof/RouteE/ExplicitConstants.lean`: `P0`, real digamma `g`,
  `g_eleven_tenths_lt_neg_one`, `S_one_lt_350`, `sqrt_lt_708`. Compiled and
  audited by math-audit.
- `proof/RouteE/ERHZeroFreeBridge.lean`: identity-theorem bridge from an entire
  ERH witness `g` to `P_F(s) ≠ 0` for `Re s > 1/2`. Compiled.
- `proof/RouteE/FiniteFieldCoverage.lean`: finite-field root certificates
  (`root_unique_of_euler`, `mem_threeRoots_of_roots`,
  `no_root_of_frobenius`); compiled and audited.
- `proof/RouteE/QuadraticObstruction.lean`: `QuadraticObstruction T` and
  `k28_twoSpan_or_quadraticObstruction`.
- `proof/RouteE/RootProductCoverage.lean`: root-product certificate alternative.

### E3 retained coverage state

- `coverage_probe.py` and `cert_gen.py` have generated
  `cert/certificates.jsonl` for all 41643 primes below 501264:
  14011 zero-root, 20678 one-root, 6945 split; every `F_p` root of the true
  cubic `h` mod `p` is a retained translated root except the special primes
  handled separately. Total retained root incidences below cutoff: 41513.
- Known structural facts: raw columns 92945; retained 92638; `keepCode` is the
  identity on `[0, 41782)`; all p<501264 roots have raw/retained index ≤ 41529;
  all 17 special columns (raw 0..14, 4899, 4900) lie in the identity prefix.
- `FiniteFieldCoverage.lean` is the finite-field soundness layer. The generic
  prime-ideal bridge (`exists_primeOfRoot_of_absNorm_prime`,
  `primeOfRoot_eq_datum`), retained-prefix scan, tree membership, pilot and
  certificate generator are under active implementation by coverage-audit and
  cert-eng (tasks 8 and 9).

### E2 analytic state and open core

- `CayleyHalfPlane.lean`, `ExponentialGapQ.lean`,
  `PhragmenLindelofExponentialGap.lean` reduce the analytic gap to explicit
  hypotheses on the logarithmic derivative. `ThreePointConcavity.lean` proves
  only the one-zero rational contribution.
- The unpaid analytic core is the finite zero-truncation/positive-real-part
  theorem for the actual completed xi of `K28Cubic.K` and the quadratic class
  field `H`: `Re X ≥ 0`, `Re Y ≥ 0` (using `P_H = P_K L_χ` and zero
  multiplicities), real-valuedness at real σ>1/2, and the three-point inequality
  at u = 1/4, 9/25, 1. Task-12 (pl-audit + xi-audit) is dedicated to this; task-10
  (math-audit) assembles the generation theorem with explicit hypotheses.
- Independent audit of E2.2 remains required before the truncated-product route
  is accepted; the audit must check the uniform `H_R'/H_R` bound and the passage
  to the limit without gaps.

### E0 OpenAI ERH migration state

- Verified reference commit `0a7d702ba75db81ba09de7600adeefcd637588c1`; OpenAI
  project pins Lean 4.34.1 and Mathlib
  `d13f23b723b8a846827a245b89c10fc7d3f11612` (Sep 24 2026). Our project is Lean
  4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Nov 16 2026).
- Minimal proof-term closure: 1016 OAI modules, 190421 Lean lines; closure
  imports only OAI.* and Mathlib.* (no external package imports inside the
  closure; external lake-manifest dependencies belong to other OAI papers).
- Target theorem: `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`
  via `critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound`.
- Current task-13 (erh-port-eng) measures the mechanical port feasibility on our
  toolchain/Mathlib; task-4 (erh-audit) owns closure/port analysis. No ERH is
  axiomatized and no ported theorem is claimed yet.

### Team assignments (round 4)

- task-8 / coverage-audit + task-9 / cert-eng: E3 generic bridge, retained prefix,
  pilot and certificate generator/completeness checker.
- task-10 / math-audit: assemble E2 generation theorem in
  `proof/RouteE/GenerationTheorem.lean` with explicit analytic hypotheses.
- task-11 / quadratic-audit: E4 wiring in `proof/RouteE/GenerationWiring.lean`
  (cover + twoSpan -> `ordinaryPiModTwo` surjectivity -> rank theorem).
- task-12 / pl-audit + xi-audit: actual xi zero representation / positivity /
  three-point concavity (`ZeroPositivity.lean`, `HadamardTruncation.lean`).
- task-13 / erh-port-eng + task-4 / erh-audit: E0 port.

## Round 5 status (December 15, 00:22)

### Conditional E2 generation assembly compiled

- New module: `proof/RouteE/GenerationTheorem.lean`.
- Focused check:
  `LEAN_NUM_THREADS=2 lake env lean proof/RouteE/GenerationTheorem.lean`.
- Result: success. Every declaration in its `assert_axioms_only` block uses
  exactly `[propext, Classical.choice, Quot.sound]`; grep finds no `sorry`,
  `admit`, or `native_decide` in the module.
- The final arithmetic theorem is
  `GenerationAnalyticInput.sqrt_lt_708 : logD < 317 → √T < 708`.
  `no_quadraticObstruction_501264` specializes `T=708²=501264` and derives a
  contradiction. `twoSpan_smallPrimeClasses_501264_of_analytic` then gives the
  BDF two-span, and `twoSpan_primeNormSmallPrimeClasses_501264_of_analytic`
  uses the already-proved BDF/prime-norm two-span equality.
- The ERH-witness theorem `twoSpan_smallPrimeClasses_501264` still takes
  `hK`, `hQ`, `hH`, and an analytic-core constructor as hypotheses. It is not an
  unconditional ERH/E0 or generation theorem.

### Newly checked analytic/arithmetic bridges

- `abs_dirichletQ_le_shift` proves the general tail
  `|dirichletQ a σ| ≤ T^(2-σ) * dirichletQ A 2` from coefficient cancellation,
  `|a n| ≤ A n`, and summability of the majorant at `2`.
- `k28_abs_rayDifferenceQ_le` uses
  `|Λ_K(n)-Re Λ_χ(n)| ≤ 2 Λ_K(n) ≤ 6 Λ(n)`, not the invalid `q_H` majorant.
- `k28_norm_qCayley_ray_tail_le` gives
  `‖Q(σ)‖ ≤ 6*rationalQ 2*T^(2-σ)/a²`, conditional on the cleared numerator
  identity. `isBoundedUnder_exp_mul_of_tail_two` turns this decay into the
  weighted real-axis PL hypothesis.
- `norm_qCayley_zero_real` evaluates `Q(1)` directly at `B=0`.
  `exp_mul_norm_qCayley_at_one` specializes PL to `z=1-b`;
  `sqrt_mul_le_of_forall_b` and `sqrt_inverse_mul_le_of_exp_bounds` take
  `b ↓ 1/2`; `pl_at_one_of_halfPlane` returns exactly the scalar inequality
  consumed by `ExplicitConstants.sqrt_lt_708`.
- `S_eleven_tenths_lt` and `S_three_halves_lower` prove the two Dirichlet-region
  estimates. The latter uses nonnegativity of the rational completed-xi value,
  rather than an unproved numerical lower bound for the full rational series.

### Remaining explicit analytic debt

- `GenerationAnalyticInput.S_one` is a separate regular value. The earlier
  draft expression `S logD qH 1` was removed because `P0` and `qH` cannot be
  evaluated separately at their cancelling pole.
- `ZeroPositivity.lean` now provides generic paired-zero positivity and
  `threePoint_S_of_pairedZero`, but retains
  `hS : ∀ {σ}, 1 < σ → xiLogDerivReal F σ = S logD q σ`.
  The `fieldQ → -ζ'_F/ζ_F` Dirichlet-region proof and summability remain open;
  they are not consequences of the numerical constants module or ERH alone.
- Still unpaid for the actual obstruction: the paired-zero representations for
  `K,H` and the entire quotient used for `Y`, the completed-xi factorization,
  analyticity/cleared numerator identity for `Q`, character unit-modulus input,
  and the ERH witnesses themselves.
- `fieldQ_le_finrank_rationalQ` and `fieldQ_le_six_rationalQ` are checked with
  an explicit absolute-degree hypothesis. A proposed concrete degree-six tower
  specialization inherited `sorryAx` from the existing class-field construction
  and was deliberately not retained in the clean assembly.

### Center-at-one zero-sum revision (interface assessment)

- The revised finite-zero-sum route can leave `GenerationAnalyticInput`
  unchanged. It would directly construct `X_nonneg`, `Y_nonneg`, and
  `threePoint`; the existing paired-zero representation is then only one
  possible sufficient interface, not a requirement of the final arithmetic.
- The outer-circle factor bound is `|(1-ρ)/(s-ρ)| ≤ 1` for
  `|ρ-1| ≤ R` and `|s-1|=2R` (the earlier `≥1` in this Round-5 note was a
  typo; the `≤1` direction is what gives the upper bound on `H_R` and hence,
  via maximum modulus, on `Re log H_R` in the inner disk). Central-zero factors
  and symmetry of the selected zero set are essential for `H_R(1/2) ≠ 0` and
  `(H_R'/H_R)(1/2)=0`.
- To obtain `O_s(A_R/R²)`, the proof must append Schwarz's lemma on a disk
  centered at `1/2` to the `O(A_R/R)` BC+Cauchy estimate. This extra Schwarz
  step is the scaling repair; it has not yet been compiled in Lean.
- The revised zero sum does not solve `hS`, Dirichlet summability, the `Q`
  numerator/regularity bridge, or ERH. Those remain separate inputs.

## Round 6 wrap-up (December 15, 00:42)

### Purposes and user instruction

- The user forwarded Astra's latest evaluation and asked the lead to describe
  the adjusted target plan, to wait for background tasks to finish before
  switching route, and to wrap up unfinished work first.
- The adjusted plan is recorded in `PLAN_PHASE2.md`. In short: unconditional
  `rank_elkies28 = 28` is the first target; on this branch the only independent
  Route E input still missing is `hgen` (ordinary `mod 2` surjectivity), while
  `hrows` comes from main's scalar + non-scalar aggregate. The three parallel
  workstreams are E0 (real ERH migration), E2 (analytic 708 bound) and E3
  (real retained coverage); full integer generation / class number are second
  priority.

### Actually compiled and audited by Round 6

- E2 conditional assembly: `proof/RouteE/GenerationTheorem.lean` compiles
  (`LEAN_NUM_THREADS=2 lake env lean`) and all retained declarations pass
  `assert_axioms_only` with `[propext, Classical.choice, Quot.sound]`; no
  `sorry`/`admit`/`native_decide`. Main theorems:
  `twoSpan_smallPrimeClasses_501264_of_analytic`,
  `twoSpan_primeNormSmallPrimeClasses_501264_of_analytic`,
  `no_quadraticObstruction_501264`, and
  `twoSpan_smallPrimeClasses_501264` (ERH-witness form). The single unpaid
  input is `hcore : ∀ O : QuadraticObstruction 501264, K28GenerationAnalyticInput O`
  (or the ERH witnesses plus that constructor).
- E2 paired-zero conditional layer: `ZeroPositivity.lean` (25 public
  declarations) and `HadamardTruncation.lean` (14 public declarations) compile
  and pass axiom audit. They still explicitly assume
  `PairedZeroLogDerivRepresentation`; therefore they are intermediate interface
  results, not the final analytic theorem.
- E4 wiring: `proof/RouteE/GenerationWiring.lean` and `E4_WIRING.md` are
  written; the first compile attempt fails only with
  `unknown module prefix 'K28OrdinaryRankGeneration'`, because the background
  `lake build K28OrdinaryRankGeneration` was still compiling
  `DirectChecks/Pivot` at wrap-up. The 5 `assert_axioms_only` checks are in the
  source but not yet executed; this is not claimed as compiled.
- E3 arithmetic: `RouteE.Coverage.PrimeSieve`, `PrimeBlock00..07`,
  `PrimeCompleteness` compile and pass axiom audit. `allPrimes : List ℕ` has
  41643 primes; `mem_allPrimes_of_prime_lt : ∀ p < 501264, Nat.Prime p →
  p ∈ allPrimes` is unconditional.
- E3 bridge/pilot: `PrimeIdealRootBridge`, `RetainedPrefix`, `TreeMembership`,
  `CoveragePilot` compile (`lake build RouteE.PrimeIdealRootBridge
  RouteE.RetainedPrefix RouteE.TreeMembership RouteE.CoveragePilot` completed
  successfully, 19969 jobs). Pilot theorems cover p=23 (no root), p=29
  (one root, retained index 15), p=41 (three roots, retained 17/18/19) and
  p=19681 (one root, retained index 2239), with clean axiom audit.
- E3 certificate core/pilot: `RouteE.Cert.Core`, `TreeLift` (208 leaf membership
  lemmas), `CoverBase`, `Cover000` (97 primes, 98 roots) compile; `Cover000`
  built via `lake build RouteE.Cert.Cover000` (13 s) and its axiom-check copy
  reports only the three standard axioms.
- E0 scratch port: 24/24 smallest leaf modules compile unmodified; the
  40-module `Comparison.CriticalLine` closure compiles 40/40 with 3 patched
  files / 11 hunks (`erh-port/patches.diff`). The full `Main` closure build is
  running; no ERH theorem has been imported into the root repository yet.
- Documentation: `AUDIT_E22.md`, `AUDIT_708.md`, `E4_WIRING.md`,
  `pilot/HANDOFF.md`, `cert/CHECKPOINT_cover.md`, `erh-port/PORT_STATUS.md`,
  and `PLAN_PHASE2.md`; plus the `route-e/cert` scripts and small manifests.

### Corrected E2 proof route (for the next phase)

- pl-audit identified errors in Astra's original center-at-1 formula: on
  `|s-1|=2R` the factors are `≤1` (not `≥3`), `H_R'/H_R(1) ≠ 0` in general, and
  a log cannot be taken on the whole `|s-1|<2R` disk when zeros remain in the
  annulus `R<|ρ-1|<2R`.
- The repaired route (verified mathematically by pl-audit, see `AUDIT_E22.md`
  and `PLAN_PHASE2.md` §2 E2) keeps the center at 1, uses the zero-free disk
  `|s-1|<R` for `log H_R`, the outer circle `|s-1|=2R` (factors `≤1`) plus
  maximum modulus for `Re log H_R ≤ log M`, the reflection symmetry
  `H_R(1-s)=H_R(s)` to get `(H_R'/H_R)(1/2)=0`, and BC+Cauchy+Schwarz to get
  `(H_R'/H_R)(s)=O_s(A_R/R²) → 0`. The resulting representation is
  `X_F(s)=lim_R Σ_{|ρ-1|≤R} m_ρ/(s-ρ)`; under ERH each zero has `Re ρ=1/2`,
  so every summand has positive real part for `Re s>1/2`. `Y` follows from the
  same radius and `m_K≤m_H`; three-point follows from the per-zero rational
  inequality and passing to the limit. This route avoids canonical products,
  absolute convergence and minimum-modulus estimates; it is not yet compiled.

### Remaining unpaid assumptions at wrap-up (do not report as done)

1. E0: `dedekindZeta_criticalLine` not yet ported into root `proof/`; `Main`
   closure build in progress (4 missing Artin modules to restore from pinned
   upstream).
2. E2: finite-zero-sum limit theorem for actual `completedXi` not yet in Lean;
   `PairedZeroLogDerivRepresentation` and `GenerationAnalyticInput`'s `hcore`
   remain explicit hypotheses. `hS` (Dirichlet identity for `xiLogDerivReal` on
   `σ>1`), summability, the cleared `Q` numerator analyticity, unit-modulus
   character input and `B(1)=0`/regular-value identifications remain open.
3. E3: only the `Cover000` 97-prime pilot is generated; full `p<501264`
   coverage, the 9 special-prime wrappers and `AllSmallPrimes` are not yet
   formalized. `Specials.lean`/`AllSmallPrimes.lean` are not generated.
4. E4: `GenerationWiring` not yet compiled (waiting for
   `K28OrdinaryRankGeneration.olean`); `hrows` is not on this branch; the
   unconditional rank theorem is not yet proved here.

### Wrap-up actions performed

- Registered all new Route E modules in `lakefile.toml` (including
  `RouteE.Cert.Core/TreeLift/CoverBase/Cover000`) and verified
  `lake build RouteE.Cert.Cover000` and the E3 pilot narrow build.
- Froze `proof/RouteE` files from all agents except the still-running E0 port
  (which writes only `erh-port/`), and removed disposable lead benchmark/scratch
  files; added `.gitignore` entries for large regenerable artifacts
  (`erh-port/port`, `erh-port/openai-math`, `cert/lean_data.json`,
  `cert/certificates.jsonl`, etc.).
- The background `lake build K28OrdinaryRankGeneration` was still compiling
  `DirectChecks` at wrap-up; it is left running so `GenerationWiring` can be
  compiled and committed as a follow-up. No new full coverage generation was
  started.
- Commits: see `git log` after this wrap-up. The branch remains
  `local/k28-erh-generation`; no push and no merge into main.

## Phase 2 checkpoint (2026-12-15, after commits `ee17e6dc` and `e97fb43c`)

### Completed and kernel-checked

- **E2 finite-zero-sum route is now proved (no paired-zero hypothesis, no
  canonical product).** `proof/RouteE/ZeroSumDivisor.lean`,
  `ZeroSumEstimates.lean`, `ZeroSumLimit.lean` prove the center-at-1/2
  finite truncation `truncatedXi F R`, the disk-log/log-derivative bounds, and
  the limit
  `tendsto_xiZeroPartialSum : CompletedXiERH F → 1/2 < s.re →
    Tendsto (fun R => xiZeroPartialSum F R s) atTop (𝓝 (xiLogDeriv F s))`.
  Consequences (all 3-axiom audited):
  `xiLogDeriv_re_nonneg_of_ERH`, `xiLogDeriv_sub_re_nonneg_of_P_of_ERH'`
  (no `B ≠ 0` assumption, uses zero-multiplicity comparison
  `analyticOrderNatAt_completedXi_le_of_differentiable`),
  `threePoint_xiLogDerivReal_of_ERH`.
- **E2 entire quotient.** `proof/RouteE/EntireQuotient.lean` constructs the
  reflection-symmetric entire function `entireQuotient K H L` with
  `completedXi_eq_mul_entireQuotient_of_pos` and
  `differentiable_entireQuotient`, `entireQuotient_ne_zero_of_ERH`.
- **E2 Dirichlet bridge and final constructor.**
  `proof/RouteE/DirichletBridge.lean` proves
  `xiLogDerivReal_eq_dirichlet`, `xiLogDerivReal_eq_S`,
  `rational_xiLogDerivReal_eq`, `diffContOnCl_qCayley_xi_of_ERH`,
  `k28_isBoundedUnder_exp_mul_qCayley_ray`, and the canonical constructor
  `k28GenerationAnalyticInput_of_entireQuotient (O) (hT) (hERHK) (hERHH)
  (hERHQ) (hreal) : K28GenerationAnalyticInput O`.  Together with
  `QuadraticObstruction.real_chi` (from new field `prime_eq_class`) every
  non-ERH analytic input is discharged.
- **E2 error bridge.** `proof/RouteE/ERHCompletedBridge.lean` proves
  `completedXi_ne_zero_of_P_ne_zero`, `CompletedXiERH_of_entireWitness`, and
  witness specialisations for `K28Cubic.K`, `ℚ`, and
  `classQuadraticH O.κ`.
- **E3 full coverage (commit `ee17e6dc`).** 508 generated certificate modules
  (82.79 MiB) prove
  `RouteE.Coverage.allSmallPrimeCover : ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
    v.asIdeal.absNorm < 501264 → Nat.Prime v.asIdeal.absNorm →
      ∃ j : Fin 92638, ordinaryClass j = ordinaryClassOfPrime v`
  and `primeCover_of_prime_lt`.  Deterministic regeneration via
  `gen_lean_certs.py` (508/508 SHA-256 match); independent audit
  `E3_audit_check.lean` 3-axiom clean.  Formal `lake build
  RouteE.Coverage.AllSmallPrimes` validation still pending (root build running).
- **E2 audit sheet.** `E2_audit_check.lean` compiles and audits 12 key E2/E0
  bridge theorems (3-axiom clean).
- **E4 assembly compiled (except root-ranked endpoints).**
  `proof/RouteE/GenerationSurjectivity.lean` (new, no import of
  `K28OrdinaryRankGeneration`) proves the coverage plus two-span transport to
  `hgen_of_cover_and_analytic`; compiled single-file, 4/4 declarations
  3-axiom clean.  `proof/RouteE/FinalGeneration.lean` was rewritten to assemble
  `hgen_of_allSmallPrimeCover_and_twoSpan`, `hgen_of_analytic`,
  `twoSpan_smallPrimeClasses_501264_of_ERH` and `hgen_of_ERH`; compiled
  single-file, 4/4 declarations 3-axiom clean.  The only remaining external
  inputs of `hgen_of_ERH` are
  `CompletedXiERH K28Cubic.K`, `CompletedXiERH ℚ`, and
  `∀ O, CompletedXiERH (classQuadraticH O.κ)`.
  `proof/RouteE/GenerationWiring.lean` was rewritten to import
  `K28OrdinaryRankGeneration`, and `proof/RouteE/FinalRank.lean` (new) wires
  the rank theorem; both wait for the root `K28OrdinaryRankGeneration.olean`.
  `proof/RouteE/OAIERH.lean` (new, untracked) states the E0 bridge from
  `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine` to
  unconditional `hgen_routeE_unconditional` and
  `twoSpan_smallPrimeClasses_501264_unconditional`; it compiles once the OAI
  sources are copied into `proof/OAI/` and registered in `lakefile.toml`
  (`"OAI.+"`, `RouteE.OAIERH`).

### Still open

1. **Root scalar/row build**: `lake build K28OrdinaryRankGeneration` in
   background (`k28rank-resume4.log`, 4 threads) — closure 3184 modules; at
   02:40 about 726 still missing (FullData 282, EvenShards 187, RowOKShards 150,
   SupportShards 93, ~14 singles).  Running alongside another session's line1
   non-scalar build (~30-48 GB), so memory stays tight (free RAM 30-38 GB);
   EvenShards take ~55 s / ~6 GB each.  After it finishes: compile
   `GenerationWiring` and `FinalRank`, and run formal
   `lake build RouteE.Coverage.AllSmallPrimes`.
2. **E0**: scratch OAI port at 1057/1080 oleans (`Main.olean` not yet; build7
   failed only on `BcfEvalRingHom` 4.36 deprecation, fixed, build8 running);
   4 Artin modules restored from pinned upstream commit; then copy `OAI/` into
   root `proof/OAI/`, register `OAI.+`, build in root, construct
   `EntireERHWitness F` from `dedekindZeta_criticalLine` in
   `proof/RouteE/OAIERH.lean`.
3. **E4 hrows**: `proof/NonScalar` and `K28OrdinaryAggregateBridge.lean` are not
   on this branch; another session is building the non-scalar aggregate in the
   read-only line1 repo (from `local/k28-ab-localized-mod2`).  The
   `hrows` hypothesis stays separate from the `hgen` proof by construction.

### Round 4 (2026-12-15 03:12): E0 landed, unconditional `hgen`

- **E0 OpenAI ERH port complete.**  Port project
  `research/.../erh-port/port` (Lean 4.36.0, Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, same Mathlib checkout as root)
  built the full `OAI.NumberTheory.ExtendedRiemannHypothesis.Main` closure:
  1080/1080 modules in the Main closure, 1082 source files total (closure 1080
  + `MinimalMain` + unbuilt `FormalConjectures`), 77 files/105 hunks adapted
  (`patches.diff` sha256 `4cadd87e…`), 4 Artin modules restored from pinned
  upstream commit `0a7d702ba75db81ba09de7600adeefcd637588c1`.
  `checkmain.out`: theorem's proof term is exactly
  `critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound`;
  axioms exactly `[propext, Classical.choice, Quot.sound]`.
- **Root landing.**  `proof/OAI/` (1082 `.lean` + `LICENSE-OpenAI`,
  byte-identical to the port) registered via `"OAI.+"` in `lakefile.toml`;
  `RouteE.OAIERH` registered and compiled in root (`lake env lean -o`,
  exit 0, 23.7 s).  `proof/RouteE/OAIERH.lean` proves, with all six
  declarations three-axiom audited:
  - `entireERHWitness_of_oai`, `completedXiERH_K28_of_oai`,
    `completedXiERH_rat_of_oai`, `completedXiERH_classQuadraticH_of_oai`;
  - `twoSpan_smallPrimeClasses_501264_unconditional`:
    `F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K))) (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 501264) = ⊤`;
  - `hgen_routeE_unconditional`:
    `Function.Surjective (K28OrdinarySemanticCompat.ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)`.
  In-root reproducibility was checked natively: `lake build
  OAI.NumberTheory.ExtendedRiemannHypothesis.Main` in the root repository
  completed successfully (exit 0, 20409 jobs, log
  `erh-port/root_oai_build.log`), rebuilding all 1080 closure modules against
  the root Mathlib; `OAIERH` was then recompiled against those root-native
  oleans (exit 0, 26.4 s, six three-axiom audits) and a root-native
  `#print axioms`/`#print` check again gave
  `[propext, Classical.choice, Quot.sound]` and proof term
  `critical_line_of_comparison …`.
- **E2 audit.**  `E2_FINAL_AUDIT.md` (independent review, 138 lines): the
  analytic chain is closed as claimed; no factor-of-2/logD/sign, cutoff or
  hypothesis mismatch; only three residual items: E0 witness (now landed),
  root `K28OrdinaryRankGeneration.olean`, and main/line1's non-scalar
  `OrdinaryPiOn 0 133640` for `hrows`.
- **Still open.**  Root `lake build K28OrdinaryRankGeneration` (EvenShards
  S237 at 03:11; then FullData/RowOK/Support + singles) followed by
  `RouteE.GenerationWiring` and `RouteE.FinalRank`; line1 non-scalar aggregate
  (batch `R0129–R0137` at 03:05, ~hours); `hrows` integration for the rank 28
  endpoint remains separate from `hgen`.

### Round 5 (2026-12-15 06:17): root K28 build, scalar tail, E4 rank endpoints

- **Root K28 build completed.** `lake build K28OrdinaryRankGeneration` finished
  `Build completed successfully (24677 jobs)` (log `k28rank-resume5.log`),
  producing `K28OrdinaryRankGeneration.olean` and all 24677 closure jobs,
  including `EvenShards`, `FullData.ExactChecks`, `RowOKShards`,
  `SupportShards`, `ScalarRows` prerequisites, `K28NormCertTree101/110`
  (169 modules), the `P3/P5/P7/P11/P17` full certificate modules, and the
  localized chain up to `K28LocalizedFiveEndpoint`.
- **Scalar tail compiled.** `lake build K28ScalarAllIntervals` finished
  `Build completed successfully (21487 jobs)` (log `lake_scalar_all.log`),
  compiling `K28RetainedColumns.Checks.G0000..G0162`, 156 `ScalarRows.H*`,
  16 `ScalarGroups.G*` and `K28ScalarAllIntervals` itself, so
  `Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows : ∀ i, 133640 ≤ i →
    ordinaryPi (FullData.A.row i) = 0` is now backed by Lake oleans.
- **E0/E2/E3 official Lake builds.** `lake build RouteE.OAIERH` completed
  `Build completed successfully (36707 jobs)` (log `lake_build_routee_oai2.log`)
  from a clean RouteE trace state (511 cert modules + coverage + E2 chain +
  OAIERH), with every OAIERH overlap axiom audit three-axiom clean.  Root
  `lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Main` also completed
  (20409 jobs, log `erh-port/root_oai_build.log`).
- **E4 rank endpoints compiled.** `lake build RouteE.FinalRank` completed
  `Build completed successfully (39993 jobs)` (log `lake_build_finalrank.log`,
  exit 0, 44 s).  Compiled and three-axiom audited:
  - `Elkies28.RouteE.rank_elkies28_of_routeE_input`
    (`hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0`, `hcover`, `hanalytic`);
  - `Elkies28.RouteE.rank_elkies28_of_routeE_analytic` (`hrows`, `hcore`);
  - `Elkies28.RouteE.rank_elkies28_of_routeE_ERH` (`hrows`, `hK`, `hQ`, `hH`);
  - `Elkies28.RouteE.ordinaryRows_of_prefix`;
  - `Elkies28.RouteE.rank_elkies28_of_routeE_unconditional` (`hrows` only;
    `hgen` discharged by `OAIERH.hgen_routeE_unconditional`);
  - `Elkies28.RouteE.rank_elkies28_of_prefix` (`hprefix : i.val < 133640 →
    ordinaryPi (FullData.A.row i) = 0` only).
- **Remaining single input for the unconditional rank theorem.** The
  non-scalar prefix `OrdinaryPiOn 0 133640` is being built by the separate
  line1 session (`proof/NonScalar`, 1336 batches, ~10 h; at 06:00 batches
  `R043x–R044x` in flight).  Once its `R000000R133640` olean tree exists,
  `proof/RouteE/FinalAssembly.lean` (to be added) instantiates
  `rank_elkies28_of_prefix` with
  `NonScalar.GeneratedAggregates.R000000R133640.ordinaryPiOn_0_133640`.
  The row hypothesis remains disjoint from the proof of `hgen`.
- **P4 status.** The 708 / `501264` analytic bound is specific to quadratic
  class-field extensions (degree 2).  For a degree-`d` abelian extension of
  `K28Cubic.K` with `log |D_K| < 317`, the same three-point/Phragmen–Lindelöf
  chain gives `sqrt(T)` growing roughly as `(175 + 78 d + 5)^2 · (1/175 +
  2/175^2)`, i.e. about `993` (T ~ 986k) for `d = 3`, already beyond the
  retained coverage cutoff `501264` (first deleted underlying prime 504817).
  Full integer class-group generation therefore requires a different analytic
  bound (or larger retained coverage) and remains deferred; it is not needed
  for the mod-two generation used in the rank 28 endpoint.

## Round 6 (2026-12-15 06:30): all Lake builds green; final assembly staged

- **E0, E2, E3, E4 all green under official Lake builds.**
  - `lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Main`: exit 0,
    20409 jobs, log `erh-port/root_oai_build.log`.
  - `lake build RouteE.OAIERH`: exit 0, 36707 jobs, log
    `lake_build_routee_oai2.log`; six OAIERH theorems plus the four
    `FinalGeneration` and three `AllSmallPrimes` theorems audited three-axiom.
  - `lake build K28OrdinaryRankGeneration`: exit 0, 24677 jobs, log
    `k28rank-resume5.log`; olean present 06:14:28.  The slowest module was
    `K28KummerWitnessData` (3.16 MB, 40,292 support factors as list literals;
    ~49 min and a 221 MB olean; a synthetic 0.9 MB list-literal benchmark took
    682.8 s, confirming superlinear elaboration cost of generated literals).
  - `lake build K28ScalarAllIntervals`: exit 0, 21487 jobs, log
    `lake_scalar_all.log`; olean 05:30:32 (checks, 156 ScalarRows, 16
    ScalarGroups, final module).
  - `lake build RouteE.FinalRank`: exit 0, 39993 jobs, 44 s, log
    `lake_build_finalrank.log`.  Two compile fixes were needed:
    `GenerationWiring` must spell `FullData.A.row i` (not `FullData.A i`) for
    the rank endpoint's `hrows`; and `FinalRank` needs
    `local instance finalRankAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
    (New.Ω.fieldEmb K28Cubic.K).toAlgebra` to synthesize
    `New.EmbeddedNumberField K28Cubic.K`.
- **Committed** `e6c0e4b3` (compiled `GenerationWiring`/`FinalRank` + docs) and
  `884c4607` (`E4_audit_check.lean`); the audit sheet was then extended with
  `twoSpan_smallPrimeClasses_501264_unconditional` and the root rank endpoint /
  scalar-tail signatures and re-run: exit 0, 26 s, all axiom sets
  `[propext, Classical.choice, Quot.sound]` (log `E4_audit_check.log`).
- **Final assembly against the read-only line1 non-scalar environment.**
  `proof/RouteE/FinalAssembly.lean` imports `RouteE.FinalRank`,
  `NonScalar.OrdinaryPiOn`, `NonScalar.GeneratedAggregates.R000000R133640`, and
  proves the target
  `Elkies28.RouteE.rank_elkies28 : Module.finrank ℤ
  EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28` from
  `R000000R133640.ordinaryPiOn_0_133640` via `rank_elkies28_of_prefix`.
  `routee_root_compat.py`: of the 9243 root modules in the import closure of
  `proof/RouteE`, 9242 sources are identical between line1 and line2; the sole
  difference is `K28LargeRamifiedFactorCover` (proof-body `rw` only, identical
  statement).  `routee_root_oleans.py`: 9240 of them have oleans in both
  repositories, 3 only in line2 (`K28BDFPrimePower`, `K28BDFQuadraticSelector`,
  `K28BDFQuadraticZeroFree`).  The mixed `LEAN_PATH` is therefore
  `routee_overlay; line1build; base` where `routee_overlay/RouteE` is a
  junction to this repository's RouteE olean directory; a probe importing
  `RouteE.FinalRank` and `NonScalar.OrdinaryPiOn` compiled exit 0 (164 s,
  three-axiom clean).  `compile_final_assembly.ps1` implements this and reports
  MISSING until `R000000R133640.olean` exists.
- **Status of the final input.** The line1 session is building the 1336
  non-scalar batches (611 shard oleans at 06:31; 977 at 08:34; ~160 batches/h,
  ETA ~10:45) followed by `batchintervals`, `aggregates1`, `aggregates2`,
  `final` via its `after_batches.ps1` pipeline.  line1 now also contains the
  terminal chain `K28OrdinaryFinalConsumer` + `K28RouteEUnconditionalRank`
  (consuming `Elkies28.RouteE.hgen_routeE_unconditional`), registered in its
  lakefile; the same aggregate olean will unblock both repositories' final
  theorem.
- **Mixed search path corrected (base-first).** An earlier probe with
  `LEAN_PATH = overlay; line1; base` worked but loaded duplicate root oleans
  (164 s).  Testing showed `lake env` appends the inherited `LEAN_PATH` after
  the repository roots, so `LEAN_PATH = <this repo>; <line1>` also works:
  `NonScalar.*` falls through to line1 while `RouteE.*`, `K28*`, `RawRoot` and
  `OAI.*` resolve locally.  The only missing local oleans were 314 `RawRoot`
  modules needed by line1's NonScalar closure (sources identical; 5.28 GB);
  they were copied into this repository's `.lake` build dir (5 s).  A probe
  importing `RouteE.FinalRank` + `NonScalar.OrdinaryPiOn` then compiled in
  46 s, three-axiom clean.  `nonscalar_root_compat.py` traversed the NonScalar
  closure: 2980 NonScalar modules, 1250 root modules, 1248 identical sources,
  2 differing only in import lines (`RawKummer`, `RawLocal`).
  `compile_final_assembly.ps1` was updated to this base-first scheme (with
  `-M 65536 -j 1`); `FinalAssembly_check.lean` is the audit sheet to run after
  the compile.  A background waiter polls for `R000000R133640.olean`, then for
  >= 62 GB free RAM, then runs the compile script.  (The waiter was later
  stopped at the user's request so that the line1 B session owns the final
  aggregate acceptance; line2 cross-checks only after B's acceptance.)

### Round 7 (2026-12-15 10:58): P4 — unconditional integer generation

- **Target.** `Function.Surjective K28OrdinaryPresentation.ordinaryPi`
  (integral, not merely mod-two, generation of the genuine ordinary class
  group by the 92,638 retained primes).
- **Mathematical scheme (P4).**  Given a non-surjective retained family,
  class-group duality gives a non-trivial class-group character
  `κ : Cl(K) →* Multiplicative New.QZ` (finite order `d = Nat.card κ.range ≥ 2`)
  trivial on all retained classes.  Its fixed field `H = classQuadraticH κ` is
  the unramified totally real cyclic extension of degree `d` (no quadratic
  assumption needed).  Set `X = ξ'_K/ξ_K`, `Z = ξ'_H/ξ_H`, `Y = (Z-X)/(d-1)`,
  `S = X+Y`; then for `σ > 1`
  `S(σ) = k28LogDiscriminant + 6 g(σ) + P0(σ) - qS(σ)` with
  `qS = ((d-2) q_K + q_H)/(d-1)`, while
  `P0 - X + Y = qR := (d q_K - q_H)/(d-1)`.  All primes of norm `< T` split
  completely in `H/K`, so the Dirichlet coefficients of `qR` vanish below `T`
  and are bounded by `2 Λ_K(n) ≤ 6 Λ_ℚ(n)`; the tail gives
  `|qR(σ)| ≤ 6 q_ℚ(2) T^{2-σ}` for `σ ≥ 2`.  Positivity of `X,Y`, the three
  point inequality inherited as a non-negative linear combination of the
  `K` and `H` three-point inequalities, and the Phragmen–Lindelof gap then
  give `√T < 708`, i.e. `T > 501264`, contradiction.  The constants
  `175, 350, 708, 501264` are unchanged; no larger coverage is needed.
- **Lean modules (all compiled + three-axiom audited):**
  - `proof/RouteE/CharacterField.lean` (21 decls): `classCharacterDegree`,
    `classCharacterDegree_ge_two`, `finrank_classQuadraticH_eq`,
    `finrank_rat_classQuadraticH`, `natAbs_discr_classQuadraticH_pow`,
    `isTotallyReal_classQuadraticH`, `fieldLogDiscriminant_classQuadraticH`,
    `classCharNontrivial`, `classCharacterL`, `classCharacter_P_factorization`,
    `card_classCharNontrivial`, `classCharRay*`, `classCharRay_nonprincipal`,
    `norm_classCharRay_le_one`, `artinHeckeL_pullback_eq_entireRayHeckeL`,
    `classCharRay_apply_of_kappa_eq_one`,
    `classCharRay_vonMangoldt_eq_of_small`.
  - `proof/RouteE/CharacterSeries.lean` (21 decls): hreal-free ray Dirichlet
    series, `fieldQ_eq_add_rayRealQ_of_factorization_{finset,prod}`,
    `combinedCoeff`, `abs_combinedCoeff_le`, `combinedCoeff_eq_zero_of_lt`,
    `abs_dirichletQ_combinedCoeff_le` (bound `6 q_ℚ(2) T^{2-σ}`).
  - `proof/RouteE/CharacterAnalytic.lean` (36 decls):
    `classCharacterQStarS`, `classCharacterQStarR`, `classCharacterS`,
    `classCharacterS_eq_S`, `threePoint_classCharacter`,
    `classCharacterQStarS_nonneg`, `classCharacterQStarS_le_six`,
    `classCharacterY_re_nonneg`, `classCharacterQStarR_tail`,
    `classCharGenerationAnalyticInput`, `no_classCharacterObstruction_501264`.
  - `proof/RouteE/IntegralGeneration.lean` (7 decls):
    `exists_classChar_of_not_surjective_ordinaryPi`,
    `surjective_ordinaryPi_of_forall_classChar`,
    `hsmall_of_allSmallPrimeCover`,
    `completedXiERH_classQuadraticH_character_of_oai`,
    **`surjective_ordinaryPi_routeE : Function.Surjective
    K28OrdinaryPresentation.ordinaryPi`**, and the mod-two bridge
    `surjective_ordinaryPiModTwo_of_surjective_ordinaryPi` /
    `surjective_ordinaryPiModTwo_routeE : Function.Surjective
    (ordinaryPiModTwo ordinaryPrime)` (route-audit recipe, compiled and
    three-axiom audited).
  - Formal Lake build: `lake build RouteE.IntegralGeneration` exit 0,
    `Build completed successfully (36715 jobs)` (logs
    `lake_build_routee_p4.log`, `lake_build_routee_p4b.log`), i.e. all four
    P4 modules are built through Lake, not only single-file `-o`.
- **Independent audit.**  `P4_AUDIT.md` (route-audit) PASS for the final
  files: scheme valid for all `d ≥ 2`; only external inputs are OAI ERH
  witnesses for `K28`, `ℚ`, `classQuadraticH κ` and E3
  `allSmallPrimeCover`; no `QuadraticObstruction` or hidden hypothesis.
  `P4_AUDIT_XI.md` (xi-audit) PASS on `CharacterField` and
  `IntegralGeneration`; lead audit sheet
  `research/.../P4_audit_check.lean` compiled exit 0 (23 s) with the exact
  target example, the mod-two bridge, and 32 audited declarations all
  `axioms ok [propext, Classical.choice, Quot.sound]`
  (log `P4_audit_check.log`).
- **Corrections to the initial draft** (recorded in `P4_PLAN.md` §4): `qS` vs
  `qR` must be distinguished; `q_ψ ≥ 0` is false (use convex-combination
  `classCharacterQStarS`); `ξ'_H/ξ_H = S` only for `d = 2` (use
  `classCharacterS`); the constructor takes `hsmall`; E3 coverage enters via
  degree-2/3 prime-class reduction.
- **P4 in the rank endpoint.**  `proof/RouteE/FinalRank.lean` now also imports
  `RouteE.IntegralGeneration` and provides
  `rank_elkies28_of_routeE_integral` and `rank_elkies28_of_prefix_integral`,
  which feed the P4 mod-two bridge `surjective_ordinaryPiModTwo_routeE` into
  `K28OrdinaryRankGeneration.rank_elkies28_of_rows_and_ordinaryModTwo_surjective`
  (so the rank theorem can be obtained from P4 integer generation without the
  E2 analytic-generation branch).  `lake build RouteE.FinalRank` exit 0,
  `Build completed successfully (40001 jobs)` (log
  `lake_build_finalrank_p4.log`); all seven rank/OAI endpoints are
  three-axiom clean.
- **Status of other work.**  line1 has completed all 1337 non-scalar batch
  oleans (10:58) and is building `batchintervals` (8 workers, started 11:06),
  then `aggregates`; the final rank `rank_elkies28` remains with the B session
  until `R000000R133640.olean` lands, after which line2 runs `FinalAssembly`
  as a cross-check.
