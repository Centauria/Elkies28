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
