# E0 OpenAI ERH port status (final, 2026-12-15 03:00)

**GO — complete.** The full OpenAI ERH `Main` closure compiles on this project's
Lean 4.36.0 / Mathlib `fc4f59e`, and the target theorem is kernel-accepted with
exactly the three standard axioms.  The scratch port lives in `erh-port/port/OAI`
(1,082 `.lean` files); the lead has copied it byte-identically to `proof/OAI` and
added `"OAI.+"` to the root `lakefile.toml` for E0 landing.  I did not modify
the root `proof/`, `lakefile.toml`, `PROGRESS.md`, or commit/push anything.

## Result (verified)

```text
theorem OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine :
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2
```

- `#print axioms dedekindZeta_criticalLine`:
  `[propext, Classical.choice, Quot.sound]` — nothing else.
- `#print dedekindZeta_criticalLine`: proof term is exactly
  `critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound`.
- Audit transcript: `port/analysis/checkmain.out` (produced by
  `lake env lean analysis\CheckMain.lean`).
- Root copy: `proof/OAI` has 1,082 `.lean` files + `LICENSE-OpenAI`, byte-identical
  to `port/OAI` (0 content differences, 0 port-only/proof-only files, checked by
  SHA-256 over all files).
- Root landing verified in place: root `.lake/build/lib/lean/OAI` has 1,081
  oleans; root `Main.olean` SHA-256 equals the port `Main.olean`
  (`0c1d71a2…2522e2`); `proof/RouteE/OAIERH.lean` (with the three fixes below)
  is byte-identical to the verified copy `port/analysis/OAIERH_test.lean`;
  root `RouteE/OAIERH.olean` built (61,536 bytes, 03:10:35) with all six
  `assert_axioms_only` passing `[propext, Classical.choice, Quot.sound]`.

## Reference, closure, and numbers

- Upstream: <https://github.com/openai/math>, commit
  `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0.
  Reference checkout: `erh-port/openai-math/lean` (retained copy; `.git` pruned).
- Toolchains: upstream Lean 4.34.1 / Mathlib
  `d13f23b723b8a846827a245b89c10fc7d3f11612`; this project Lean 4.36.0 / Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Closure numbers (all `OAI.*`; verified by transitive import parser that handles
  `public`/`private`/`meta` prefixes and `import all`):
  - five proof roots closure: **1,016 modules** (`root_closure`; matches
    `closure-modules.txt`);
  - `OAI.NumberTheory.ExtendedRiemannHypothesis.Main` closure: **1,080 modules**
    = 1,016 + 53 restored upstream modules + 10 `LFunction.*` + `Main`;
  - added local helper `MinimalMain.lean` (imports only the five proof roots):
    closure **1,017 modules** (1,016 + itself), i.e. 64 fewer than `Main`;
  - port tree: **1,082 `.lean` files** = 1,080 `Main` closure + `MinimalMain` +
    unmodified upstream `FormalConjectures`; 1,081 oleans built (only
    `FormalConjectures` unbuilt, outside `Main` closure).
- Build status: **1,080/1,080 `Main` closure oleans built**, including
  `Main.olean` (33,360 bytes, 2026-12-15 02:57:05).
- Source modifications: **77 files / 105 hunks**, all 4.36/Mathlib drift; full
  diff in `patches.diff` (75,243 bytes).  Four of the patched files are restored
  upstream modules (`Artin.Basic`, `Artin.BrauerRelation`, `Artin.BrauerRelative`,
  `Artin.EulerPolynomial`).  No `sorry`/`admit`/`native_decide` introduced.
  Provenance: `provenance.json`.

## Exact working build command

Scratch project: `erh-port/port/lakefile.toml` (`name = "OAIErhPort"`,
`require mathlib from path "D:/Spaces/Lean/Elkies28-line2/.lake/packages/mathlib"`,
`lean_lib OAI` with `srcDir = "."`, `globs = ["OAI.+"]`), `lean-toolchain`
`leanprover/lean4:v4.36.0`, offline; it reuses the root Mathlib oleans.

```powershell
cd research/elkies28-rank/generation/route-e/erh-port/port
$env:LEAN_NUM_THREADS = '2'
lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Main
```

Wrapper used for captured logs:

```powershell
pwsh -NoProfile -File tools\run_build.ps1 -Target OAI.NumberTheory.ExtendedRiemannHypothesis.Main -LogName main_build11 -Threads 2 -Cores 2
```

Final build: exit 0, wall 261.6 s, 1081 oleans (log
`port/analysis/main_build11.log`, JSON `port/analysis/main_build11.json`).
Incremental from-scratch history (2 threads, port project):

| build | wall s | new Built | failing modules | notes |
|---|---:|---:|---:|---|
| 1 | 1.1 | 0 | — | early target smoke |
| 3 | 402.4 | 60 | 30 | 705 oleans at start; full error taxonomy |
| 4 | 648.2 | 124 | 30 | after batch fixing build3 |
| 5 | 1161.1 | 168 | 11 | 997 oleans; only 6 files left after fixes |
| 6 | 598.1 | 59 | 1 | `HeatTilt` deprecation |
| 7 | 67.4 | 1 | 1 | `BcfEvalRingHom` |
| 8 | 48.8 | 1 | 1 | `BoundedC1` |
| 9 | 201.8 | 8 | 1 | `ProductMarkLaw` timeout |
| 10 | 53.5 | 1 | 1 | `PiMarkLaw` `fintype_prod` timeout |
| 11 | 261.6 | 13 | 0 | **success, exit 0** |

(`main_build2` was interrupted by a DSH restart and has no JSON log; it built the
first ~600 oleans.)  Total measured wall time of builds 3–11: ~57 min at 2
threads; a clean root rebuild should be much faster with the root build's higher
parallelism (the root build had already produced `Main.olean` and 1,079/1,080
closure oleans within ~3 min of starting while this was written).

## API drift fixed (77 files, 105 hunks)

Representative categories; the authoritative list is `provenance.json`
(`patched_for_lean_4_36`) and `patches.diff`.

1. **`BoundedContinuousFunction.coe_*` deprecation** → `FunLike.coe_*` and add
   `Pi.smul_apply` before `smul_eq_mul`: `HeatTilt`, `BcfEvalRingHom`,
   `BoundedC1`, `HeatLogBCF`.
2. **`Nat.strong_induction_on` binder renamed** `h` → `ind`: 16 files, including
   `Activation/MaskPrice/Basic`, `Pressure/{Exchange/TagPressure,Mask/Compare,
   Mask/Envelope,Mask/ProofModel,Mask/ProofRegular,Tag/ArtinHasse,Tag/Valuation}`,
   `TensorRate/{NoFork,StrictComparison}`, `Arith/Artin/{BrauerRelative,Basic}`,
   `Arith/Gauge/{Exact,Minkowski}`, `Schanuel/TensorPrice/Tensor`,
   `Schanuel/ThermalPrice/Operator`, `Tensor/Tropical/Object`.
3. **`padicValNat` vs `multiplicity` split** → insert `Nat.padicValNat_def`
   rewrites/bridges: `Pressure/Tag/Valuation`, `PadicLogarithms/Log/{Exp,Series}`,
   `Arith/Local/Frob`, `Arith/Place/Log`, `Arith/CFT/Existence`,
   `Primes/Digit/Exists`.
4. **`Ideal.absNorm` vs `Nat.card`** → bridge with `← Ideal.absNorm_eq_natCard`
   (`Ideal.absNorm_eq_natCard` now needs `[IsDedekindDomain] [Infinite]`):
   `Place/{Residue,Unramified}`, `Thesis/LocalHaar`, `Primes/FrobRestrict`,
   `LFunction/Galois`, `Primes/FrobAPI`, `Primes/Digit/{Box,Exists}`.
5. **`AbsoluteValue.Completion` is now a structure** wrapping
   `UniformSpace.Completion (WithAbs v)`: `Arith/Place/Defs` (structure/API
   adaptation), `LFunction/Hecke` (`toCompletion` composition, `algebraMap_def`,
   `toCompletion_coe`).
6. **Inducing lemmas for arbitrary-predicate subtypes**: `IsInducing.subtypeVal`
   now only covers `Set` subtypes; use `IsEmbedding.subtypeVal.isInducing`:
   `Schanuel/TensorPrice/Basic` (also `[instance, instance_reducible]` topology),
   `TensorRate/Compactness`, `Shared/SpectralBooks/Rigidity` or `Geodesic`
   (`Schanuel/Cube/Geodesic`).
7. **Monoid-finiteness rename** `Submonoid.FG` → `IsMulFG`:
   `Schanuel/TensorHeight/{FiniteGeneration,Weights}`, `Arith/Cft/Existence` etc.
   (`isMulFG_iff`, `exists_of_isMulFG`, `Subsemigroup.closure` in `fg_cut`).
8. **Calculus/derivative rename**: `HasFDerivAtFilter.comp_hasDerivAt` gone →
   `HasFDerivAt.comp_hasDerivAt 0 hh ha` (`Activation/Gain/Variation`, plus
   `import Mathlib.Analysis.Calculus.Deriv.Comp`).
9. **Module/import visibility**: public theorems need `public import` for
   instances (`Pressure/Exchange/Coeff`: `public import Mathlib.Algebra.Algebra.Rat`
   for `Algebra ℚ K`); missing transitive imports added (`Mathlib.Data.Nat.Bitwise`/
   `Batteries.Data.Nat.Bitwise` in `Shared/Batcher`, `Mathlib.SetTheory.Cardinal.NatCard`
   in `Arith/Local/Frob`, `Mathlib.Data.Finset.Max` in `Tensor/Diagonal/HostCargo`,
   `Mathlib.MeasureTheory.Function.Floor` in `Zeta/RiemannReal`, `HaarToSphere`,
   `DiscontinuousSubgroup`, `TensorProduct.Prod`).
10. **`Set.indicator_nonneg` / `indicator_of_notMem` binder inference**:
    `Resonance/Secant/{Budget,Accounting}` (give explicit `s`, `f`, typed lambda).
11. **`Module.End.mul_apply` / matrix rewrites**: `Arith/Artin/EulerPolynomial`
    (`Module.End.mul_apply`), `Arith/Geometry/Count` (`Matrix.mul_apply`),
    `Shared/Compound` (qualify `Matrix.det_apply'`, `Matrix.mul_apply`).
12. **`EventuallyEqSet` API**: `Pressure/TerminalVariational` uses
    `Filter.EventuallyEqSet.refl (ae μ) B`.
13. **Heartbeat/isDefEq timeouts fixed structurally, not by `sorry`**:
    - `CovarianceMatrix`: avoid expected-type unfolding of `multivariateGaussian`
      by composing `ContinuousAt.tendsto.comp` and writing the kernel lambda
      explicitly; `HeatLogBCF`/`StableLogIntensity`: `maxHeartbeats` 800000 and
      `FunLike.coe_*` simp sets;
    - `ProductMarkLaw`: `simp_rw [ih ...]` did not rewrite under the integral
      (missing `x y` args after `generalizing`), leaving a recursive
      `finiteCascadeLogRecursion` in the integrand; fixed with explicit `hstep`,
      `simp only [finiteCascadeLogRecursion]`, then `fractional_log_moment_prod_add`;
    - `PiMarkLaw`: give `Integrable.fintype_prod` explicit `f` and use
      `Integrable.fintype_prod (f := ...) hI` against `Measure.pi` directly.
14. **Other**: `Finite.one_lt_card`/`X_pow_sub_X_ne_zero` (`Arith/Local/Frob`),
    `RingOfIntegers.coe_injective`/`AlgEquiv.restrictScalars_apply`
    (`Primes/FrobRestrict`), `IsLocalRing.jacobson_eq_maximalIdeal`
    (`Arith/Local/Adic`), `inter_mem` via literal `∩` (`Arith/Adele/Ray`),
    `Ideal.ramificationIdx'` removal (`Primes/Digit/Exists`), `price` topology
    (`TensorPrice/Basic`), `Finset.exists_max_image` import (`HostCargo`),
    `Kernel` simp set, `Admissible` explicit `C`, `Geodesic` `hpclosed`/`hind`.

## Bridge to Route E (isolated plan)

The mathematical bridge is already present in the root project:

- `RouteE.ERHZeroFreeBridge.P_ne_zero_of_entire_erh_witness` takes an entire `g`
  with `g s = (s-1) * NumberField.dedekindZeta F s` on `1 < s.re` and the
  critical-line property, and yields `ElkiesAnalyticInterface.P F s ≠ 0` for
  `1/2 < s.re`.
- `RouteE.GenerationTheorem.EntireERHWitness F` has exactly the fields
  `g`, `differentiable`, `series`, `critical` needed by that theorem.
- `proof/RouteE/OAIERH.lean` (already written by the lead) packages
  `dedekindZeta_criticalLine` as `entireERHWitness_of_oai`, then proves
  `completedXiERH_K28_of_oai`, `completedXiERH_rat_of_oai`,
  `completedXiERH_classQuadraticH_of_oai`, and the unconditional generation /
  ordinary mod-two surjectivity theorems.  This is the preferred landing file.
  Three edits were required for it to elaborate and have been applied in the
  root file (found by compiling a copy against the root oleans + port OAI
  closure; the verified copy is
  `port/analysis/OAIERH_test.lean`, transcript `port/analysis/OAIERH_test.out`,
  exit 0 in 22.2 s with all six `assert_axioms_only` passing):
  1. declare `local instance oaiErhAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
     (New.Ω.fieldEmb K28Cubic.K).toAlgebra` (needed for the
     `New.EmbeddedNumberField K28Cubic.K` instance used by `classQuadraticH`;
     `ERHCompletedBridge` has the same local instance, not a global one);
  2. `entireERHWitness_of_oai` must be `noncomputable def`, using
     `Classical.choose`/`Classical.choose_spec` (`EntireERHWitness F` is a
     `Type`; `obtain` on the `Exists` fails with "can only eliminate into
     Prop");
  3. `CompletedXiERH_K28_of_witness` takes only the witness argument (drop the
     extra `K28Cubic.K` in the call).
- `port/analysis/ERHPortBridge.lean` is an independent minimal bridge draft
  (`P_ne_zero_of_re_gt_half`, `P_K28Cubic_ne_zero`,
  `P_classQuadraticH_ne_zero`, `P_rat_ne_zero`) if a smaller module is wanted.
- Recommended root build target once `proof/OAI` is in place:
  `lake build RouteE.OAIERH` (or `OAI.NumberTheory.ExtendedRiemannHypothesis.Main`
  first, then `RouteE.OAIERH`).  `MinimalMain.lean` is available if the root
  project prefers to skip the 64 restored Artin/CFT + LFunction modules
  (1,016-module closure, same theorem statement).

## Artifacts

- `PORT_STATUS.md` (this file)
- `patches.diff` — all 77 source modifications (105 hunks; baseline: 1,080
  pristine upstream modules; 53 restored + `FormalConjectures` + `MinimalMain`
  are outside the diff and listed in `provenance.json`)
- `provenance.json` — upstream commit, restored modules, patched list, closure
  counts, build/audit metadata
- `port/analysis/checkmain.out` — `#print sig` / `#print axioms` / `#print`
  transcript for the audited theorem
- `port/analysis/main_build*.log` / `.json` — per-build logs and timings
- `port/analysis/minimal_closure_modules.txt`, `closure-modules.txt`,
  `closure-sha256.csv`, `retained-files.txt`, `retained-sha256.csv` — closure /
  integrity analysis
- `port/analysis/E0_LANDING_MANIFEST.md` — E0 landing steps
- `port/` — scratch Lake project, sources (`OAI/`), and oleans (ignored)
