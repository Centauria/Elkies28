# Route E / ERH minimal port plan and tested status

Date: 2026-12-14.  Workspace branch: `local/k28-erh-generation`.
This document distinguishes **compiled evidence**, **static source analysis**, and
**future work**.  It does not claim that ERH has been ported.

## 1. Exact upstream source and result

Upstream: <https://github.com/openai/math>, commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0.
The reference checkout was verified with `git rev-parse HEAD` before the authorized
prune.  Its `.git` directory was then deliberately removed.  Post-prune integrity is
therefore checked by `retained-sha256.csv`, not by a now-unavailable Git command:
1,033 retained files were rehashed with **0 mismatches**.

Key inspected files (all paths below are under
`research/elkies28-rank/generation/route-e/erh-port/openai-math/`):

- `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean`
  (`cd2c234a1f865a27ffe19df1f563f93266c7923a973a0653d13cc9d275fd6462`)
- `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean`
  (`2610816e06f754d62007326ef6c9883af8fe292a500082eccc4a79534ba2ec0e`)
- `lean/docs/384.md`
  (`d539aae241456e56a3f295cc603af83f1a206a28e8aaa042341ae123fc7387be`)
- `lean/lean-toolchain`, `lean/lakefile.lean`, `lean/lake-manifest.json`, `LICENSE`
- `Rational.lean`, `DedekindZeta.lean`, `Comparison/CriticalLine.lean`,
  `Primes/Target.lean`, `Primes/Digit/Defs.lean`, `Activation/Statement.lean`, and
  `Comparison/Gain.lean` under `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/`.

`Main.lean:16-21` defines `dedekindZeta_criticalLine` with the exact proof term

```lean
critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound
```

Its type is definitionally `CriticalLine` (`Rational.lean:17-21`):

```lean
∀ (K : Type) [Field K] [NumberField K],
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
    (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)
```

The five proof roots are:

1. `OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine`
2. `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem`
3. `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists`
4. `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem`
5. `OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain`

The comparator statement files use `sorry` to state the challenge; they are **not**
imports of the solution and must not be copied into this port.  No `sorry`, new
axiom, `native_decide`, or replacement theorem is permitted here.

## 2. Exact dependency slice and external dependencies

Reproduction: run `analyze_closure.py` and inspect:

- `closure-modules.txt`: 1,016 OAI module names.
- `closure-files.txt`: their source paths.
- `closure-sha256.csv`: per-file lines, bytes, and SHA-256.
- `closure-topological.txt`: dependency-first order (leaf height 0; maximum 29).
- `external-imports.txt`: every direct non-OAI import in the slice.
- `dependency-analysis.json`, `stage-analysis.json`: counts and incremental stages.

The exact five-root proof slice is **1,016 modules / 190,421 physical lines**.
It has 99 leaves.  Its direct external imports are only:

- 416 distinct `Mathlib.*` modules (37 OAI files import all of `Mathlib`), and
- `Lean`, `Lean.Elab.Tactic.Basic`, `Lean.Elab.Tactic.ElabTerm`.

Thus the proof slice imports **no** `PrimeNumberTheoremAnd`, `StrongPNT`, `TauCeti`,
or other third-party package, despite those packages occurring in the upstream Lake
configuration.  It is Mathlib plus Lean only.  The full upstream `lakefile.lean`
should not be used as the minimal build definition.

Do not confuse these larger scopes with the proof slice:

- compiling upstream `Main.lean` itself also imports `LFunction.CriticalStrip` and
  reaches **1,080 modules / 199,518 lines** (the extra 64 are downstream RH/Hecke/
  Artin infrastructure, not needed for the Dedekind proof term);
- `FormalConjectures.lean` reaches **1,081 / 199,784**, adding GRH/Dirichlet and
  cyclotomic material.  It is outside the minimal Route E task.

## 3. Toolchains and exact-reference feasibility

- Upstream `lean-toolchain`: `leanprover/lean4:v4.34.1`.
- Upstream Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Project `lean-toolchain`: `leanprover/lean4:v4.36.0`.
- Project Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Installed elan toolchains: 4.30.0, 4.33.1, 4.36.0; **4.34.1 is absent**.
- The reference has no `.lake/packages`; the current project Mathlib worktree and
  oleans are fc4f/4.36.  The d13f Git object exists locally, but that is not a d13f
  build.  Never mix `.olean` files across these toolchain versions.

Consequently an exact 4.34.1/d13f reference build is **not available offline now**.
It would require an isolated 4.34.1 toolchain and compatible d13f dependency build.
The actionable route is a source port against 4.36/fc4f, with small compiled slices,
not a full upstream `lake build` and not a toolchain change in this repository.

Static diff triage found that 391 of 415 directly imported concrete Mathlib files
changed between d13f and fc4f.  This is a warning surface, **not 391 known errors**.
Only compiler results such as those below establish compatibility or incompatibility.

## 4. Compiled evidence on Lean 4.36.0 / Mathlib fc4f

Command per file: `LEAN_NUM_THREADS=2 lake env lean <port-file>` from the workspace
root.  Reproduction: `compile_smoke.ps1`; machine-readable evidence:
`smoke-report.json`; stderr/stdout: `build-logs/`.

These five upstream files (200 lines total) were copied byte-for-byte into `port/`
and all exited **0** without source edits:

| Module | Lines | Seconds | SHA-256 (source = port) |
|---|---:|---:|---|
| `OAI.NumberTheory.Transcendence.Basic` | 19 | 9.468 | `e1d70e4a03dd7ca175bcb3aa833f975352f5f0aebb7fc5b83f6a2e9f591117e3` |
| `OAI.NumberTheory.Transcendence.Arith.RingOfIntegers` | 23 | 9.142 | `64a42b1c88babfef12e7ac177d7982c6c888e5cfec043d18262ea600176b85eb` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.PrincipalDefs` | 24 | 9.953 | `d7462057ed630f8b080325eadc5eb439e459cb9369ec160034a00a19ee30bef1` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Width` | 28 | 10.337 | `cee78fdc8c2c6bcb6a2237838834ee792a9f3854f274c2d1de32ff9471078af6` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta` | 106 | 11.022 | `33f57ade7123b5d11231f074d23d934639f287f78e0f25854f35176f09f8efa8` |

In particular, current Mathlib accepts the `module` / `public import` syntax and the
`IsContinuation`, analytic-uniqueness, meromorphic-order, and simple-pole proofs in
`DedekindZeta.lean`.  The small ring-of-integers `SMulCommClass` proof also compiles.
No API incompatibility was observed in these five files.

`Rational.lean` is the next vertical-slice file, but is **not claimed compiled here**.
The static symbol check finds `LSeries_one_eq_riemannZeta`,
`riemannZeta_eq_inv_sub_mul`, `riemannZeta_def_of_ne_zero`,
`riemannZeta_ne_zero_of_one_le_re`, `Ideal.absNorm_span_natCast`, and
`Ideal.span_singleton_absNorm_le` in current Mathlib.  Actual elaboration is still
required.  Further mechanical porting and its status are coordinated in
`PORT_STATUS.md` by the porting worker.

## 5. Dependency-ordered minimal migration

The stage sizes below are generated from actual imports.  After stage 1,
"incremental" excludes modules already present in earlier stages.

| Stage | Deliverable | Modules / physical lines |
|---|---|---:|
| 0 | Five smoke files above | 5 / 200, compiled |
| 1 | Finish `Comparison.CriticalLine`, including `DedekindZeta`, `Rational`, and the generic comparison deduction | 40 / 5,734 standalone |
| 2 | Prove `Primes.Digit.Exists.hasDigitPrimes` | +55 / +14,038 |
| 3 | Prove `Primes.Theorem.primeTarget` | +106 / +18,818 |
| 4 | Prove `Activation.Theorem.arithmeticBound` | +442 / +92,541 |
| 5 | Prove `Comparison.UnboundedGain.gainLowerBound` | +373 / +59,290 |
| 6 | Thin wrapper containing only the five proof imports and `dedekindZeta_criticalLine` | about 25 new lines |

Total after stages 1-5: **1,016 / 190,421**, plus the thin wrapper.  Use
`closure-topological.txt` inside each stage; do not rely on alphabetical order.

Immediate first-five checklist for the next worker:

1. `DedekindZeta.lean`: already compiled unchanged; emit its `.olean` for dependents.
2. `Rational.lean`: elaborate unchanged, then fix only errors actually reported.
3. `Primes/Chebotarev.lean` and `Primes/Excess.lean`: port their leaf dependencies
   first according to `closure-topological.txt`.
4. `Primes/Target.lean`: check the exact `PrimeTarget` proposition.
5. `Comparison/CriticalLine.lean`: compile `critical_line_of_comparison` with its
   four explicit hypotheses; this is a real theorem before the four large inputs
   are proved, not an axiomatization of them.

After every edit, rerun the affected module and its reverse dependencies.  Record
the first exact compiler diagnostic and minimal API rename in `PORT_STATUS.md`.
Do not "fix" a file merely because its Mathlib dependency appears in the diff list.

Only after all five roots compile should the wrapper be built.  Then audit
`#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`
and replay the relevant oleans.  RH, Hecke, Artin, `FormalConjectures`, comparator,
GRH, and ABC/Vojta are later, separate milestones.

## 6. Exact glue to Route E

Inspected project sources:

- `proof/K28Cubic.lean:142`: `abbrev K : Type := AdjoinRoot hQ`; line 151 supplies
  `NumberField K`.
- `proof/K28QuadraticDegree.lean:63-65`: `classQuadraticH` is a `Type` through
  `New.fixedFieldOf`; its existing field/number-field instances can be supplied to
  the universally quantified OAI theorem.
- `proof/AnalyticInterface.lean:125-160`: `ElkiesAnalyticInterface.P F` is entire
  and agrees with `(s - 1) * NumberField.dedekindZeta F s` for `1 < s.re`.
- `proof/RouteE/ERHZeroFreeBridge.lean:24-61` (pre-existing untracked work, not
  modified or compiled in this task): proves identity with `P` and transports an
  entire critical-line witness to `P F s ≠ 0` when `1 / 2 < s.re`.

Once the wrapper exists, the intended application is simply:

```lean
obtain ⟨g, hg, hg1, hgseries, hgcritical⟩ :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine F
have hP := Elkies28.RouteE.P_ne_zero_of_entire_erh_witness
  F g hg hgseries hgcritical hs
```

`hg1` is part of the upstream theorem but is not an argument of the current bridge.
No restatement of `dedekindZeta` is needed: both sides use
`NumberField.dedekindZeta`.  The bridge's identity theorem handles the difference
between choosing OAI's entire witness and the project's existing `P`.

## 7. Current blocker and next action

There is no mathematical or statement-level blocker in the compiled smoke slice.
The blocker to a full proof is scale: **1,011 modules / 190,221 upstream lines remain
after the five smoke files**, and most of the DAG has not been elaborated on fc4f.
The next actionable step is the `DedekindZeta.olean` → `Rational.lean` vertical
slice, followed by stage 1 in dependency-first order.  Any claim beyond the five
compiled files must be supported by a new entry in `PORT_STATUS.md` and its logs.

## 8. Final E0 result (2026-12-15 03:00) — completed

The scale blocker in §7 is resolved.  The full `Main` closure compiles on Lean
4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

- **1,080/1,080** `Main`-closure oleans built in the scratch project
  `erh-port/port` (1,081 of 1,082 port `.lean` modules; only `FormalConjectures`,
  outside the closure, is unbuilt).
- Final build: `lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Main`
  (`LEAN_NUM_THREADS=2`), exit 0, wall 261.6 s, log
  `port/analysis/main_build11.log`; 1,081 oleans.
- `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine` is
  kernel-accepted; `#print axioms` = `[propext, Classical.choice, Quot.sound]`
  and `#print` shows proof term
  `critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound`
  (transcript `port/analysis/checkmain.out`).
- Source drift fixes: **77 files / 105 hunks**, recorded in `patches.diff` and
  `provenance.json`; 53 restored upstream modules are listed in `provenance.json`.
  The categorised API-mismatch list is in `PORT_STATUS.md`.
- Port tree `erh-port/port/OAI` (1,082 `.lean` files + `LICENSE-OpenAI`) was
  copied byte-identically by the lead to root `proof/OAI`, and `"OAI.+"` was
  added to the root `K28Proof` globs.  `proof/RouteE/OAIERH.lean` is the
  landing module that turns the ported theorem into `EntireERHWitness`,
  `CompletedXiERH` for `K28Cubic.K`, `ℚ`, and `classQuadraticH O.κ`, and the
  unconditional generation/surjectivity statements.
- `MinimalMain.lean` imports only the five proof roots (1,016-module closure,
  same theorem statement) if the root build wants to skip the 64 restored
  Artin/CFT and `LFunction` modules.

See `PORT_STATUS.md` for the full measurement table, build commands, artifact
list, and bridge plan.  This supersedes §7 as the current status.
