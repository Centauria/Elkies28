# E0 OpenAI ERH port status (checkpoint 2026-12-15 00:42)

This is a checkpoint, not a claim that `dedekindZeta_criticalLine` has been
ported into the main repository. The working port lives in the ignored scratch
directory `erh-port/port`; the root `proof/` and `lakefile.toml` are untouched
by the port.

## Reference and closure

- Repository: <https://github.com/openai/math>
- Fixed commit: `0a7d702ba75db81ba09de7600adeefcd637588c1`
- Target theorem:
  `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`
  (proof term `critical_line_of_comparison Primes.primeTarget hasDigitPrimes
  arithmeticBound gainLowerBound`).
- Minimal closure of the five proof roots (`Comparison.CriticalLine`,
  `Primes.Theorem`, `Primes.Digit.Exists`, `Activation.Theorem`,
  `Comparison.UnboundedGain`): **1016 OAI modules / 190421 Lean lines**.
  Closure imports only `OAI.*` and `Mathlib.*`; external packages in the
  upstream lake manifest belong to other papers, not to this closure.
- Full upstream `Main` closure: 1080 modules / 199518 lines. The extra 64 are
  4 missing Artin modules plus 53 Artin/CFT/FilterAverage modules plus 10
  `LFunction.*` plus `Main`. The 4 Artin modules must be restored from the
  pinned upstream commit for a full `Main` build; they are absent from the
  initially prepared reference tree.
- Superseded figures: the earlier "698 modules" was not an import closure.

## Toolchain

- OpenAI pin: Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- This project: Lean 4.36.0, Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Scratch project `erh-port/port`: `lakefile.toml` with `name = "OAIErhPort"`,
  `require mathlib from path "D:/Spaces/Lean/Elkies28-line2/.lake/packages/mathlib"`,
  `lean_lib OAI` with `globs = ["OAI.+"]`, `srcDir = "."`, and `lean-toolchain`
  copied from the root (4.36.0). It is offline and reuses root Mathlib oleans.
- Build command:

  ```powershell
  cd research/elkies28-rank/generation/route-e/erh-port/port
  $env:LEAN_NUM_THREADS = '2'
  lake build OAI.NumberTheory.ExtendedRiemannHypothesis.Main
  ```

## Verified progress

- 24/24 smallest pure-Mathlib leaf modules compile unmodified (72.3 s total,
  3.6-10.0 s each; only non-fatal warnings about module-system imports).
- `Comparison.CriticalLine` 40-module closure: **40/40 oleans built, exit 0**
  (final incremental run 43.9 s wall, 2 threads). Build attempts: 59.6 s
  (2 failures), 44.9 s (1 failure), 43.9 s (success).
- Patches: 3 files / 11 hunks so far, recorded in `patches.diff`:
  - `Price/Geometry/Base.lean`: `.ofSetLike _ _` -> `.ofSetLike Cell`
    (Mathlib made `B` / `SetLike` implicit).
  - `Transcendence/Arith/Place/Defs.lean`: 9 hunks; two `fg` lemma updates and
    adaptation of `AbsoluteValue.Completion` to its new structure API
    (`toCompletion`, `ofCompletion`, `isometryEquiv`, `algebraMap_def`,
    `norm_coe`, `denseRange_coe`; added `completionEquiv_algebraMap`).
  - `Transcendence/Arith/Place/Value.lean`: 1 line replacing `simp [WithZero.exp]`
    with `rw [..., NNReal.coe_zpow, WithZero.log_exp]`.
- No `sorry`/`admit`/`native_decide` reported in the built modules; no target
  theorem claimed yet.
- Static audit notes from `erh-audit`: 6 files / 7 `import all` edges (notably
  `TensorRate/Hull.lean` uses private lemmas in `Schanuel/Cube/Geodesic.lean`),
  and 6 `public meta import` files; these remain risks for the full closure and
  are to be diagnosed by actual compilation, not rewritten preemptively.

## In progress / next steps

1. Finish the full `Main` closure build (up to 1080 modules). The 4 missing
   Artin modules are to be restored into `port/OAI` from a sparse clone of the
   pinned commit, with sha256 provenance.
2. Verify `#print sig` and `#print axioms` for
   `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine`
   (only `propext`, `Classical.choice`, `Quot.sound`), and check the proof term
   `critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound
   gainLowerBound`.
3. Bridge the ported theorem into this repository through an isolated namespace
   (a new Lake-registered module) and derive unconditional
   `ElkiesAnalyticInterface.P F s ≠ 0` for `Re s > 1/2`, specializing to
   `K28Cubic.K`, `K28Backward.classQuadraticH κ`, and `ℚ`.
4. Record final patches, wall times and memory; keep LICENSE/NOTICE attribution.

## Artifacts

- `ERH_PORT_PLAN.md`: closure and migration analysis.
- `closure-*.txt`, `retained-*.txt`, `closure-sha256.csv`, `external-imports.txt`:
  closure analysis.
- `patches.diff`: all source modifications (currently 3 files).
- `provenance.json`: upstream commit and restored-module provenance.
- `port/analysis/`: logs and JSON for the scratch builds (ignored, 1.2 GB).
- `port/`: scratch project sources and build products (ignored).
