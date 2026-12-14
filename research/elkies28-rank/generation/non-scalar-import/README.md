# Selective non-scalar ordinary-relation import

## Scope and provenance

Branch `local/k28-ab-localized-mod2`. The selected source is the read-only
repository `D:\Spaces\Lean\Elkies28-line2` at commit
`e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb`.

The total copied source area contains 3268 `NonScalar` files (approximately
5.0 GiB of source). This is **not** a claim that all of those files or the full
ordinary aggregate have been verified here.

`pilot-dependencies.json` was computed by `inspect_dependencies.py`. It lists
only the 58 new local `NonScalar.*` modules needed by the two targets
`NonScalar.GeneratedPilotAssembly` and `NonScalar.OrdinaryPiOn`: 2,681,009
source bytes. Every one of these 58 modules matches the source repository's Git
blob at the recorded commit. The check used path-aware `git hash-object`, not
unfiltered raw-EOL hashing. Before committing, the only local cleanup was removal
of the extra blank line after `end Elkies28.NonScalar` in
`proof/NonScalar/OrdinaryPiOn.lean`; its proof text is unchanged.

Three shared source files were also selected from exactly that source commit:

- `proof/RawKummer.lean`: compact-root import compatibility, while retaining
  the original `RawRootAll` import and its `RawRoot` open namespace. Dropping
  that older library was checked and rejected: it caused
  `proof/K28ValuationAtoms.lean:13` to report unknown namespace
  `Elkies28.K28CompactRoot.RawRoot`. The checked final compatibility version is
  therefore intentionally not a byte-identical copy of the source's initially
  suggested three-file import replacement.
- `proof/RawLocal.lean`: remove one ordinary-presentation import from this graph.
- `proof/K28LargeRamifiedFactorCover.lean`: use the corresponding
  `HeightOneSpectrum.classGroupMk_eq_mk0` simplification theorem.

Their actual Lean expressions and the definitions of `OrdinaryPiOn` and
`ordinaryPi` are retained. This is not different-generated-numerical evidence:
it is ordinary integer-principal-relation Lean source, imported selectively.

## What was actually verified here

1. `lake --no-ansi --fail-fast build NonScalar.GeneratedPilotAssembly:leanArts`
   completed with return code 0 in about 658.6 seconds.
2. `lake --no-ansi --fail-fast build NonScalar.OrdinaryPiOn:leanArts`
   completed with return code 0 after the deeper module was made available.
3. `research/elkies28-rank/generation/non-scalar-import/PilotAxiomAudit.lean`
   was actually run. The exact printed result is

   ```text
   theorem Elkies28.NonScalar.ordinaryPiOn_0_20 : Elkies28.NonScalar.OrdinaryPiOn 0 20
   'Elkies28.NonScalar.ordinaryPiOn_0_20' depends on axioms: [propext, Classical.choice, Quot.sound]
   axioms ok: Elkies28.NonScalar.ordinaryPiOn_0_20
   ```

4. `inspect_dependencies.py --check`, using the DSH bundled Python,
   deterministically reconstructs the dependency manifest and confirms it
   without changing any proof source.

`OrdinaryPiOn 0 20` is the actual proposition that, for `i : Fin 149155`,
`0 ≤ i.val < 20` implies the ordinary integer relation
`ordinaryPi (FullData.A.row i) = 0`. This is much stronger than an arbitrary
finite localized pilot but is **only the first twenty rows**, not all
149,155 integer rows and not matrix-kernel or ordinary-generation evidence.

The omitted generated scalar/numerator data and literal matrix-row data are
Lean declarations in the source, including the signed and fibre-specific prime
proofs required by `NonScalar.ClassRowFinal`; external reports are not being
used as substitutes for them. The local OL eans were produced by this branch's
build, not transplanted from another repository's cache. The joint registered
replay, `lake build LocalizedCoverageBound:leanArts
NonScalar.GeneratedPilotAssembly:leanArts NonScalar.OrdinaryPiOn:leanArts`,
also completed with return code 0 in 9488.5499 ms. Its log is
`pilot-package.stdout.log` and ends `Build completed successfully (20121 jobs)`.

## The pending full aggregate and the move to the other machine

The complete intended arithmetic import is `OrdinaryPiOn 0 133640`, to be joined
to the known 15,515 scalar-tail relations. Two initial local attempts to build
larger aggregates were stopped by the root's resource guard (return code 124):
no mathematical compile error and no complete ordinary aggregate were produced.
Their monitored owned-process-group working sets grew too high. The intervals
were the full aggregate and the first 10,000-row interval, not a successful
partial batch. Existing cached modules and the 20-row verification remain valid.

The user subsequently reported that the other machine had reached the final
aggregate build and would push a new commit. The full aggregate is therefore
**pending receipt of that result**, and no further complete local aggregate was
started. It may be used in pending integration development, without labelling
it unconditionally verified before its new commit, final signature and axiom
record are obtained. In particular, do not add a Lean axiom, `sorry`, opaque
arithmetic input, or replace `OrdinaryPiOn` to bypass this receipt check.

## Rejected extensions

No extra full Smith computation, integral ordinary-generation proof, class
number, class-number equal-to-`2^20` assertion, GRH, or zero evaluation defect
is supplied by this import. The existing ordinary `lower>=20` plus the retained
image dimension upper `<=20` does not establish surjectivity. Nor is this a
reason to continue a sequence of four-row manual B4 patches.

The remaining source outside the 58-module manifest is work in progress. It is
not silently staged as proven mathematics. Later import and validation notes
must identify the actual new source commit rather than treating the old source
commit as the full finished verification.

Local stdout/stderr diagnostics and process records are retained for
reproduction, but this source/provenance checkpoint does not include replay
`.txt` files, `.lake` artifacts, large logs, or unrelated working-tree drafts.

## Exact aggregate consumer and final compatibility replay

`proof/K28OrdinaryAggregateBridge.lean` proves that the proposed input
`OrdinaryPiOn 0 133640`, combined with `ordinaryPi_A_allScalarRows`, gives all
149155 actual ordinary integer row relations. Its second theorem gives
`rank elkies28 <= 28 + finrank(ker characterEvaluation)`. Its third retains
genuine `Function.Surjective (ordinaryPiModTwo ordinaryPrime)` as an additional
input and concludes the original rank equality. All three direct declarations
use only the standard three axioms. This is a precise connection, not receipt
of the full aggregate or a proof of ordinary generation.

Initial compilation required the higher recursion-depth setting of the scalar
interface and opening `Elkies28.K28OrdinarySemanticCompat` for
`ordinaryPiModTwo`. That successful source has SHA256
`2E7FB5A05D9B83ADFBD4A842F861CA8FD5996DD89E90ECB2FAB9281C604D3849`.

Deleting `RawRootAll` had caused an actual missing namespace
`Elkies28.K28CompactRoot.RawRoot` at `proof/K28ValuationAtoms.lean:13`.
Restoring that import and the established raw-root open namespace preserves
the existing valuation API, while the explicit `K28CompactRoot` import keeps
the new source compatibility. No arithmetic declaration, raw-coordinate
transport, ordinaryPi definition or class-generation rule was redefined.

After the repair, the combined registered build of the aggregate bridge,
the short-class corrected cover, the existing `K28RootDatumAdapter`, the
coverage bound, and the two `NonScalar` interval targets returned 0 in
464896.3854 ms. The successful combined job count includes dependency replay.
Unverified source outside the 58-module manifest is not part of this checkpoint.
