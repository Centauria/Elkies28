# Elkies28 project: source integration and migration record

**Status: the root `K28Arithmetic.Audit` subsequently completed with RC0 on
37,513 Lake jobs, as recorded below and in the fixed Batch 15 receipt.** This is
an integration result, not a proof of rank 28. The current project-wide diagram
is [PROOF_FLOW.mmd](PROOF_FLOW.mmd). Intermediate "NOT YET" passages below are
retained as a dated record of obstacles encountered before that completion.

The default target remains `K28Audit.All`. `K28Arithmetic.Audit` is an additional
audit, not a substitute for it. Neither document nor the new interface proves
the original rank 28 target.

## Baseline and structure

The adopted main baseline is commit
`845543ff357e95dccc2fda57fb2d633d144a9f5e`. Its `lakefile.toml`,
`lake-manifest.json`, `lean-toolchain`, `proof/`, `docs/` and main README were
copied from that revision without changing its proof declarations. Tooling remains
Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

`proof/K28Arithmetic.lean` is the aggregate of 26 arithmetic component endpoints.
`proof/K28Arithmetic/Audit.lean` also imports main's independent audit and pins
representative scalar, right-F2-kernel, valuation and finite-index declarations.
The default target is still only `K28Audit.All`, so branch arithmetic is not
inserted as a hidden main hypothesis. The parallel API audit covering all 18
records (17 unique same-module/different-byte modules) retains every main
provider. No downstream source edit is prescribed by the reviewed public types:
see `ARITHMETIC_API-OVERLAP.tsv` and `ARITHMETIC_API-VERIFICATION.json`.

## Provider and provenance counts

The final exact-import closure includes `public import` commands and strips
nested comments, line comments and strings before scanning imports. The
`UpperGapUnified` documentation examples are therefore not spurious imports, and
`DedekindZetaZeroFree` module names are formed from the actual package root.

| Item | Count |
|---|---:|
| Endpoint modules under `K28Arithmetic` | 26 |
| Selected providers (including main reuses) | 9,287 |
| Reused main providers | 138 |
| Non-main providers written/read for the migration | 9,149 |
| Those still byte-identical to their source | 9,135 |
| New files written in the final synchronization | 5,512 |
| Pre-existing identical files retained | 3,637 |
| Owned spurious files removed (`UpperGapInterface`) | 1 |
| Lean files now under `proof/` | 9,632 |

`ARITHMETIC_PROVIDER-MAP.tsv` records each provider's original path, output path,
module and input hash. `ARITHMETIC_PROVIDERS.sha256` is the output receipt for
9,149 migrated non-main files, including repaired hashes for the two repaired
files. Run `sha256sum -c research/elkies28-rank/checks/ArithmeticIntegration/ARITHMETIC_PROVIDERS.sha256` from the repository root.
All 9,149 entries passed again after migration commit `f42c7c1`.
Canonical `.scratch/dk-sw-layer-36/source` and the historical `research/` trees
are read only in this restructuring; they are not used as mutable build roots.

After that commit, actual Lake builds exposed a module-registration defect: the
explicit root list contained the selected entrypoints but omitted imported
provider files such as `RawKummer`, `K28UniversalPrincipalRelations`,
`K28IntegralKernelObstruction` and `K28MaximalClosure`. This was not a Lean proof
failure. `lakefile.toml` now uses `globs` for all 9,632 actual modules under
`proof/`, rather than only the previous 509 roots. Every previous root remains
included, `defaultTargets = ["K28Audit.All"]` is unchanged, and this configuration
change has not changed any `proof/` source bytes.

## Seven transparent declarations (including one data witness)

The real expanded import graph reaches seven declarations using the prohibited
`opaque` keyword. Six are propositions and have only that keyword changed to
`theorem`: names, binder syntax and proof bodies are unchanged. The seventh returns
a value of the form `{z // P z}` and therefore cannot be a `theorem`.

For that data witness, the original auxiliary-field and norm-descent construction
is retained as a proved existential theorem. The public declaration again returns
`{z // P z}` using `Classical.choose` and `Classical.choose_spec`, rather than an
opaque witness. Its public name, binders and return type are preserved. The exact
computational representative is **not** claimed to be identical to the original
opaque witness. The one downstream consumer uses only its underlying unit and the
two proved compatibility properties. `Classical.choice` is one of the allowed three
foundational axioms; no additional premise or custom axiom is introduced.

There are no new `sorry`, `admit`, `native_decide`, `opaque`, `unsafe` or
`External.*` declarations in the selected source after scanning with comments and
strings removed. Canonical sources remain unchanged. The original provider paths
and original input SHA-256 hashes are retained; output hashes are now
b2376ada8838f4e03ad43e10c1c0999788a2a7b70ce0d68e5f0a4e0f94bda4ea and
210cb003cdf50c89a7bab73a9777662af746f05835bcc33d76f16b29ff45d676. The exact
existence-extraction metadata is in `ARITHMETIC_TRANSPARENCY.json`.

Both modules and the downstream consumer now compile: see
[ARITHMETIC_BATCH01.md](../research/elkies28-rank/checks/ArithmeticIntegration/ARITHMETIC_BATCH01.md). Their seven public declarations,
the new existence theorem and `fullIdeleToClass_equivariant` have nine signature
and axiom reports using only the three standard axioms. This is a bounded
verification result, not completion of the migrated aggregate. A separate fourth
non-byte-identical file, `Lib/ClassField/Global/FullIdeleCohomology`, contains only
a local synthesis-depth elaboration option needed for the original idele proofs.


## Exactly what is retained and what is not

Retained matrix results include the full 15,515 literal scalar row relations and
the exact right F2-kernel basis of the actual retained matrix, together with
`A * retainedN = 2 • ANHalf` and the explicit F2 minor inverse. **The old manual
inference to the complete integral/local Smith data is refuted and is not
retained as a theorem.** For example, `A = [[-3,-3],[-3,1]]`, `N=(1,1)^T`, and
`H=(-3,-1)^T` have the same stated inputs, yet `det A = -12` and its Smith form is
`diag(1,12)`. An odd minor can lie inside the unit Smith block.

The `smxdac9lu/m1` submission has independently replayed all three small modules
from copied sources with RC0 and exactly eleven standard-only axiom reports. Its
bounded acceptance covers the generic augmented-row-space rank formula and the
four-order countermodel. The literal `FullData.A` specialization retains both
its residual-rank premise `hres` and original-rank premise `hrank`. The external
M4RI/PLUQ residual computation is not Lean evidence here, and no K28 Smith,
generation or integral-kernel result has been accepted from this interface.

Non-scalar valuation formulas describe only the supplied root certificate/datum,
$p \nmid b$, and matching modular-root congruence. The actual example remains a
single entry at zero-based row 16, retained column 19, not an entire row relation.
The `smxdac9lu/m2` valuation component has now received bounded acceptance in the
new main Lake project. Its two targets were built in 121 and 118 seconds; a later
single-target RC0 invocation replayed those hash-matched artifacts rather than
freshly recompiling them. Its ten target declarations have expanded signatures
and only standard axioms. This accepts reusable raw/scaled norm-factorization
formulas and datum-to-certificate prime identification, plus one actual matrix
entry; it is not an entire row relation.

The quotient cardinality facts retain all row, surjectivity, lower-rank and
analytic premises. In particular, `¬3 ∣ Nat.card presentedQuotient` does not
exclude an extra factor 5, so it does not prove odd-primary saturation or
integral-kernel equality.

The `smxdac9lu/m3` finite-index component has also received bounded acceptance.
Its `K28OddPrimaryFiniteIndex` build returned RC0 after 21,951 jobs; all eight
target declarations have expanded signatures and standard-only axiom reports.
The accepted results are the finite-group order trichotomy/dichotomy and the
conditional two-rank, surjectivity, class-card-divides-presented-card and
class-number consequences. Their row, generation, lower-rank, analytic and
mod-three premises remain explicit and are not supplied by this component.
The reported extra-factor-five countermodel correctly delimits the result: this
is not odd-primary saturation or integral-kernel exactness.

Still open mathematically, and not hidden by source restructuring:

* all 133,640 remaining non-scalar row relations `ordinaryPi (FullData.A i) = 0`;
* integral ordinary generation and then tail mod-square generation;
* genuine class-number data and a complete odd-primary presentation;
* non-scalar zero-cell coverage, CSR-to-class lifting, and exact integral kernel;
* final assembly of the target `g_S = 13` and `finrank ℤ Elkies28.Point = 28`.

The unconditional BDF Corollary 5.2 cutoff audit remains a negative bounded result
for that specific small cutoff, not a proof that small primes do not generate.

## Validation still to finish before merging

The original main `K28Audit.All` build completed with raw
`MAIN_BASELINE_RC=0` and `Build completed successfully (19211 jobs)`. Parsing the
whole log produced 2,297 axiom reports, including 34 final `K28Audit.All` audit
reports, with no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
That does not establish the original rank-28 target and is not the migrated
arithmetic aggregate. The default-target build must also be checked under the
final module-registration configuration.

The first candidate replay reached Lean but failed on omitted imported Lake
modules, before elaborating the candidate declarations; its module-registration
repair is discussed above. After that repair, both valuation modules compiled
successfully and their ten target declarations passed the axiom audit. The larger
joint replay later reached its time limit on other dependencies, but it did not
invalidate those completed target artifacts. A separate
`K28OddPrimaryFiniteIndex` build subsequently completed RC0 with its eight target
axiom reports. All three submitted candidate directions have now received
bounded acceptance; that does not prove the original rank target.

The two transparent source modules and their downstream `Factorization` consumer
have completed focused Lean builds. The separate full `K28Arithmetic.Audit` build
has other failing targets and has not yet obtained a complete RC0 result.

The first full right-kernel replay timed out at its job limit after 44 distinct
RC0 modules. A separate continuation reached fourteen additional RC0 modules
before its own job time limit, for 58 distinct successful builds across the two
segments. It was not restarted after that timeout and is not being reported as a
completed 539-module fresh run. The related background jobs must not be killed
merely to make room for the migration unless a new instruction explicitly asks
for them to stop.

For this VM, use the current Lake-5 thread setting rather than the unsupported
Lake `-j1` flag:

```bash
LEAN_NUM_THREADS=1 lake build K28Audit.All
LEAN_NUM_THREADS=1 lake build K28ValuationAtoms K28Row16ValuationAtom K28OddPrimaryFiniteIndex
```

Further required evidence to add before saying the restructuring is ready to
merge:

1. Raw exit zero and relevant axiom reports for main's `K28Audit.All` and the
   migrated arithmetic endpoints, with a distinction between partial caches and
   fresh compilation.
2. Direct compilation of the two repaired class-field modules, recording that no
   `opaque` declaration remains and that consumers still have their intended types.
3. Source-level audit of still-missing non-scalar producer/CSR bridges. Never use
   a conditional bridge, matrix kernel alone, or the refuted Smith interpretation
   as an ordinary-generation or exact-kernel substitute.
4. Only after the new interface is reproducible, formulate a scoped main-merge
   operation preserving the new paths and removing no other contributor's
   uncommitted files. No push is implied by this migration checkpoint.

## Batch 08 compatibility checkpoint

`ARITHMETIC_BATCH08.md` records six repaired modules and their actual direct
consumers: HolomorphicFamilies/GaloisCovers, the class-field chain through
K28QuadraticBackward, HighestVectorsAndFiltration/SquareIntegrability, and
ZeroTerm/ThetaInvariance. These are fresh private compilations against cached
current Main dependencies, with 23 named expanded signatures and standard-only
axiom reports. They are not root-Lake evidence for the aggregate.

The repairs preserve the original statements and assumptions: typed matrix and
Riemann-form normalization, explicit idele-class additive conversion,
file-local synthesis depth for the two consumer files, direct projection
identities for the positive compression, and declaration-local heartbeat bounds
where real default-limit failures occurred. The proposal using
`starProjection_apply` merely as an extra simp lemma was rejected because it
loops. The preliminary untyped Riemann-form proof was likewise rejected.

In `smxeb0f9h`, m3/d3 verified six fresh root builds of unchanged adelic
modules. The coordinator independently verified the source/object receipts and
ran its 23-declaration expanded signature/axiom audit with standard axioms only.
No character, aggregate or rank result was accepted from that direction.

The six adopted output hashes were updated in `ARITHMETIC_PROVIDERS.sha256`,
whose 9,149-file check passes. The actual current-root Lake validation then
completed with `ROOT_TARGETS_RC=0`, 29,605 jobs and all 23 required expanded
signatures and standard-only axiom reports. It finished at
2026-12-08T14:01:32Z; the machine-written receipt is
`ARITHMETIC_BATCH08-ROOT-VALIDATION.json`.

An earlier root-verifier had timed out waiting one hour for the shared lock
without starting Lean, so that is not treated as a proof failure. The old full
aggregate returned 1 and listed exactly the four subsequently repaired modules.
The new complete post-patch `K28Arithmetic.Audit` then returned **1**, with
remaining elaboration failures in `Lib.DiscreteSeries.Rigidity.KernelFixes`
(three reported error lines) and `Lib.PadicHodge.Characters` (six error lines,
including a heartbeat limit and a dependent unknown declaration). The selected
batch's root RC0 is therefore not a full-migration green light. A new
`smxes0ewr` run has begun separate repairs of those two modules.

## Batch 09 accepted KernelFixes component

Only `smxes0ewr/m1/d2` is accepted: its `KernelFixes` repair aligns generated
submodule instance priorities and adjusts the existing proof steps without
changing the two public theorem statements. Coordinator replay passed RC0 for
patched source, `SquareIntegrability`, the sole direct importer `Grading`, and
the expanded signature/axiom audit.

The actual current-root Lake build also returns RC0: KernelFixes 9.3 s and
Grading 10 s, 18,401 Lake jobs including caches. The machine receipt is
`ARITHMETIC_BATCH09-ROOT-VALIDATION.json`, and the scope is documented in
`ARITHMETIC_BATCH09.md`. Five axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`.

The other direction, `Characters`, was accepted separately in Batch 10. No
post-Batch09 aggregate return code is claimed. The source patch changes one
migrated file and its single provider output hash.

## Batch 10 accepted Characters component

Only `smxes0ewr/m2/d1` is included. Explicit ring/additive-homomorphism
polynomial evaluation and positive-finrank nonzero-map extraction repair
`Characters` without changing public statements or increasing resource limits.
Coordinator replay compiled Characters, its sole direct importer
`AttachedRepresentations`, and the stated integration dependencies. Six
expanded signatures and six axiom reports use only the three permitted
foundational axioms.

The actual root Lake targets also return RC0: Characters 12.0 s, its direct
consumer 3.8 s, 18,629 Lake jobs including cached dependencies. The receipt
is `ARITHMETIC_BATCH10-ROOT-VALIDATION.json`, with scope and failed attempts in
`ARITHMETIC_BATCH10.md`. The adopted-provider hash check includes the new
Characters source.

The subsequent complete aggregate has five elaboration errors in the newly
reached `New.Reduction.Zeros.PrimeError`, plus Lake's final build-failure line.
These errors were repaired in Batch 11. They did not indicate a regression in
the accepted KernelFixes or Characters modules.

## Batch 11 accepted PrimeError component

`smxev7otx` finished with two matching accepted solutions. Combined disjoint
proofs restore finite-exponent/roots instances and explicit character-cardinal
duality, explicitly typed quotient positivity, and the coherent quotient
CommGroup instance. Public statements and imports are unchanged and no larger
resource bound or added premise is used. Both complete integrated patches
produce exactly `0bc7ca55…` from the original `7fbdf18e…` source.

The coordinator's fresh complete-mirror replay passed all eight targets,
including both actual direct importers and two audits. It parsed 26 axiom
reports on 16 distinct declarations (including repeated consumer reports), all
standard only. The source was then byte-identically adopted and the actual root
Lake build returned RC0 with 29,761 jobs: PrimeError 16 s and direct
importers 3.5/3.0 s. All 12 root expanded signatures and axiom reports passed.
The machine receipt and detailed scope are `ARITHMETIC_BATCH11-ROOT-VALIDATION.json`
and `ARITHMETIC_BATCH11.md`.

A new root `K28Arithmetic.Audit` attempt then got past PrimeError but failed on
an import-layer duplicate `Matrix.det_blockDiagonal'`: `LowerBoundLocal` and
`DedekindZetaZeroFree.Algebra.Matrices.DependentBlockDeterminant` both provide
the same mathematical determinant identity, with different defining proofs
and implicit binder order. These were investigated in `smxewx8z8`. It did not
close the complete arithmetic aggregate.

## Batch 12 bounded determinant de-duplication

The accepted `smxewx8z8/m1/d1` candidate imports the vendored determinant into
`LowerBoundLocal` and removes the local duplicate theorem. Coordinator replay
compiled 21 test items with their expected outcomes, including direct and
chained consumers and eight standard-axiom reports; 18 artifacts were fresh.
Patch round-trip independently reproduced the exact candidate bytes.

The public determinant has the same mathematical statement and the actual
repository consumers compile, but this is not binder-identical API preservation:
implicit/universe ordering and named arguments differ, and the vendored
`@[simp]` is now visible. Cross-proofs verified both formulations. The opposite
single-file re-export produced a separately validated negative boundary under
Lean 4.36's module restrictions; it supplies no adopted patch.

After adoption, `K28Audit.All` plus Select migration consumers returned RC0 on
the root project: 19,219 Lake jobs in 7,424.80 seconds, with 34 final main-audit
reports using only standard axioms. This does not pretend all jobs were fresh
recompilations. The separate `8fec8a9` commit removed only previously tracked
logs, with no Lean changes. Complete `K28Arithmetic` still fails on a duplicate
`FractionalIdeal.toPrincipalIdeal_eq_one_iff`, now studied in `smxf2qvy5`.
Details are in `ARITHMETIC_BATCH12.md` and
`ARITHMETIC_BATCH12-ROOT-VALIDATION.json`.

The 133,640 non-scalar rows, ordinary generation and saturation,
integral-kernel exactness, real class-number comparison, final descent wiring,
and rank 28 itself remain open. No push, PR or merge is authorized by this
checkpoint, and the pre-existing scalar log modification is not staged.


## Batch 13 bounded FractionalIdeal de-duplication

`smxf2qvy5/m1/d1` was independently replayed from copied source with root artifact
fallback removed. Its 26 expected-positive tests and five expected boundary
failures all matched, with 36 fresh artifacts and 12 standard-only axiom reports.
The candidate imports `TauCeti.RingTheory.FractionalIdeal.Operations` and removes
only the old local theorem. The old explicit `[IsDomain R]` binder is absent from
the surviving migrated type; the old-context mathematical conclusion remains
available and generalized, but fully-explicit API callers are not identical.
The actual local consumers retain their public types.

After adoption, the selected root targets including `K28Audit.All` completed RC0
with 19,221 Lake jobs. Earlier launcher timeouts are not treated as Lean
failures; preserved caches led to the final successful 189.08-second resumed
invocation, not a whole fresh-repository build. All 34 final main audit reports
remain standard-only. Validation detail: `ARITHMETIC_BATCH13.md` and
`ARITHMETIC_BATCH13-ROOT-VALIDATION.json`.

The next genuine blocker is `ClassGroup.mk_eq_one_iff_exists`; the source-level
companion duplicate `ClassGroup.mk_toPrincipalIdeal` is being handled with it in
`smxf8ne75`, rather than left for another one-symbol patch. K28Arithmetic.Audit
has not been completed. All ordinary-generation, non-scalar-row, exact-kernel,
class-number, Selmer and rank gaps remain open. No `.log` files are staged.


## Batch 14 bounded ClassGroup and classGroupMk repair

The literal two-removal ClassGroup patch was tested and correctly failed on one
additional real duplicate, `HeightOneSpectrum.classGroupMk`. The accepted
`smxf8ne75` candidate therefore handles exactly that additional definition as
well as the original pair, using the existing migrated ClassGroup.Basic
declarations instead of wrapper declarations.

Coordinator replay checked both source/proof unions, removed root-artifact
fallback, and matched 44 positive and six intended boundary results, with 68
fresh artifacts and 68 standard-only axiom reports (34 component/consumer plus
34 private main-audit reports). The ClassGroup public pair retains its math but
changes IsDomain/instance order. The additional classGroupMk has the same body
and type; original, migrated and candidate transparency probes all succeeded
independently. No identity claim is made for the pair's fully explicit API.

A focused current-root Lake build then passed with 20,533 jobs and raw RC0 on
LowerBoundLocal, the relevant migrated inputs and the actual three direct
consumers plus descendant chain. That 44.20-second invocation includes cached
earlier artifacts and does not assert an all-fresh main repository rebuild, nor
a green K28Arithmetic.Audit. The next actual blocker is
`HeightOneSpectrum.comapOfNeBot`. `smxfcuvit` has separate repair and census
directions, with no new candidate accepted here. See `ARITHMETIC_BATCH14.md`
and `ARITHMETIC_BATCH14-ROOT-VALIDATION.json`.

Original rank, remaining non-scalar relations, ordinary generation, exact
integral kernel, class-number data and final Selmer/descent stay open. No new
`.log` files are tracked.


## Batch 15 verified Ideal.Basic migration and two-direction census

`smxfcuvit` is finished with two checked outcomes: `m2/d1` gives a real-closure
inventory of the three LowerBoundLocal / DedekindDomain.Ideal.Basic declaration
collisions, and `m1/d2` supplies the minimal complete migration for exactly
those declarations. The pair-only experiment is retained as an expected failure
at `eq_maximalIdeal`, not as a passing repair.

Independent replay uses the adopted candidate SHA
`935139eed194dd799e5f5d52bab4703b7ed9df061ce05837847b87f9672b90bb` and patch
`9425a0b80f25121e9a71f967890c393ff076908e243bcdfad82e0e56f7e7be65`.
It passed all 55 expected-positive targets and two intended negatives,
with 95 regular fresh artifacts and 221 standard-only axiom reports.
Fresh `K28Arithmetic`, `K28Audit.All`, and `K28Arithmetic/Audit` all passed;
eight arithmetic `assert_axioms_only` checks were actually run.

The migrated projection has fewer instance premises and remains `simp`, but does
not preserve old inferred `defeq/backward_defeq` tags. This is a disclosed API
change, not binder-identical API preservation. The complete inventory and scope
are in `research/elkies28-rank/checks/IdealBasicCollisionCensus/VERIFICATION.md`.
The replay receipt is `ARITHMETIC_BATCH15-VERIFICATION.json` and the detailed
handoff scope is `ARITHMETIC_BATCH15.md`.

The actual root integration check is still a separate operation. Private audited
success is not an unconditional rank or ordinary-generation theorem. Complete
133,640 non-scalar relations, generation/saturation, exact integral kernel,
ordinary class number and final Selmer/descent remain outside accepted scope.
No runtime logs or `.olean` files are included on Git.


## Root K28Arithmetic.Audit completed

The actual root `K28Arithmetic.Audit` (`jmxfh42c4`) completed after adopting the
validated LBL candidate, returning raw RC 0 on 37,513 Lake jobs in 16,255.71
seconds. Arithmetic-specific assertions number eight; the nested original
`K28Audit.All` adds a separately accounted 34 auxiliaries, plus two fundamental
checker propositions. All checks were satisfied, with only standard axioms.

This closes the root migration validation boundary of the selected migrated
component. It does not transform existing `ordinary_class_card_dvd_presented_card`
or `rank_ge_92618` into full non-scalar relations, ordinary generation, exact
integral kernel, or the original rank theorem. `research/elkies28-rank/checks/ArithmeticIntegration/ARITHMETIC_BATCH15-VERIFICATION.json`
now records this concrete root receipt; prior private replay and cache results
are separately distinguished.
