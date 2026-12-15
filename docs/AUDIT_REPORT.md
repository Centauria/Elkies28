# Integration audit report

This report records the independent source audit and the acceptance protocol
used for the Elkies28 rank-28 integration. It is not based on the earlier
A/B/E status reports alone: the referenced commits, trees, import closure, file
objects, and source conflicts were re-checked in a separate integration
repository.

## Baselines reviewed

| Repository | Reviewed commit | Role |
| --- | --- | --- |
| `origin/main` | `e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb` | reviewed main baseline; source of the generated NonScalar tree |
| A (`D:\Spaces\Lean\Elkies28`) | `139af2947ef23b937c9ef28ba0b467c1f62db1e7` | read-only algebraic components; adopted copy at `a447f78fbafc6e9dfb08e966f5ac0c02fc56ebaa` |
| B (`D:\Spaces\Lean\Elkies28-line1`) | `0d629b8bea848f013f3694a077ef3bf7a67ac9b9` | delivery branch `local/k28-ab-localized-mod2` |
| E (`D:\Spaces\Lean\Elkies28-line2`) | `b3453eeba9986b3a3af8f2558e69d0721397d759` | stable E line; OAI/Route E source commit `94d1bd37f2d0009974b86ad7dda66956ed1db2c6` |

The B/main merge base is
`de48962e4b8bc27e00208b98b5d31e635f6d30c3`. B's relevant delivery sequence
was inspected in order:

```text
118d3a8d  old localized research baseline
2e0ed7e3  A's eleven ported components
9d6ecf08  B range-20 bridge
2b66d5a7  E OAI, Route E, and BDF port
9847cdea  B final consumer
0d629b8b  final acceptance and delivery record
```

The earlier essential mathematical commits `bcfa56ce`, `ff0ebd5a`, and
`541b526b` are ancestors of the reviewed B head. The integration therefore did
not rely only on the final five commits; it audited the complete import closure
and selected the files needed from the whole B development.

The reviewed B acceptance documents were:

- `research/elkies28-rank/generation/ordinary-nonscalar-acceptance/DELIVERY_MANIFEST.md`
- `.../FINAL_ACCEPTANCE.md`
- `.../COMPONENT_ACCEPTANCE.md`
- `.../A_E_ACCEPTANCE.md`
- `.../STATUS.md`
- `.../final-rank-audit.log`
- `.../final-consumer.log`
- `.../e-hgen-port-build.log`

The delivery checksums recorded by B for `K28OrdinaryFinalConsumer.lean`,
`K28RouteEUnconditionalRank.lean`, and `K28OrdinaryRangeTwenty.lean` were
re-computed and match the listed B file objects. The final B theorem wrapper
and consumer were then checked against the selected source.

## Target and original object

The final declaration in `proof/K28RouteEUnconditionalRank.lean` is

```lean
theorem rank_elkies28 :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28OrdinaryFinalConsumer.rank_elkies28_of_ordinaryModTwo_surjective
    Elkies28.RouteE.hgen_routeE_unconditional
```

It is a global root declaration, not a theorem inside a namespace named after
the module. `#check` in `K28Audit.Rank28` pins the exact type.

A repository-wide search of `proof/` found exactly one definition of
`elkies28`, at `proof/LowerBoundLocal.lean:12`, in the original namespace

```lean
namespace EllipticCurveRank
namespace WeierstrassCurve
def elkies28 : _root_.WeierstrassCurve.Affine ℚ where ...
```

No replacement definition, proxy point group, or altered target type was
introduced. The A, B, and E worktrees were read-only throughout.

## Merge history and reference

The integration was rebuilt on local `main` from
`e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb`. The reviewed branch heads were
merged in the requested A, E, B order with real two-parent merges, without
squash or cherry-pick:

| Merge | Merge commit | Second parent |
| --- | --- | --- |
| A | `7c01506bdd1ebfbd29d305f8d51bcb02dc68e3ba` | A `139af2947ef23b937c9ef28ba0b467c1f62db1e7` |
| E | `c0c94febc8d548e12bec6767507d08780ffdbe71` | E `b3453eeba9986b3a3af8f2558e69d0721397d759` |
| B | `8b97e36f5af7461699b030448e949b90b2ebedb7` | B `0d629b8bea848f013f3694a077ef3bf7a67ac9b9` |

The first parent of each merge is the preceding local-main commit; the first
parent of the A merge is the `e3fc753...` baseline. The original branch commits
remain in the commit graph. The trees of the merge commits were resolved
selectively to the audited rank-28 source, and the excluded material is listed
below. The earlier single-commit reference
`acb7a87963d4e5cd0684bb45b8718bf9b9c2e62c` on
`integration/elkies28-rank28` is retained only for comparison and is not an
ancestor of this merge line.

## Source selection and exclusion record

1. **Authoritative NonScalar tree.** All 3,268 files of `proof/NonScalar/`
   (3,267 Lean modules plus `Columns.tsv`, about 5.2 GiB) come from
   `origin/main`. B's normal branch diff deletes this tree; the integration
   did not accept those deletions and did not duplicate the tree from B.
   B's delivery explicitly says this generated prerequisite must be supplied by
   integration. The reviewed main tree has 1,337 Batches, 1,337 BatchIntervals,
   93 Blocks, and 149 Aggregates.
2. **A merge.** The A branch head was merged to preserve its history. The
   resolved tree adopts only the ten A components used by the rank closure:
   `K28AB1Final`, `K28HiddenCharacterBasis`, `K28HiddenDimension`,
   `K28HiddenKummerData`, `K28HiddenProduct`, `K28JointIndependence`,
   `K28ResidueLocalBridge`, `K28RetainedLocalRank`,
   `K28RetainedQuadratic`, and `K28SquareProduct`. All ten blobs equal the
   reference tree. `K28AB3ModTwoExact.lean` and all other A branch material
   (the AB2/AB4-AB26 developments, integer/index experiments, and A
   documentation/scripts) are excluded from the tree.
3. **E merge.** The E branch head was merged to preserve its history. The
   resolved tree takes the 1,080-file OAI port, its
   `proof/OAI/LICENSE-OpenAI`, and the 549-file Route E port used by the rank
   closure; their blobs equal the reference tree and B's port. Excluded from
   the tree are `OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean`,
   `OAI/NumberTheory/ExtendedRiemannHypothesis/MinimalMain.lean`, and
   `RouteE/CharacterAnalytic.lean`, `CharacterField.lean`,
   `CharacterSeries.lean`, `FinalRank.lean`, `GenerationWiring.lean`,
   `IntegralGeneration.lean`, and `RootProductCoverage.lean` (the later
   integer ordinary-class generation and E-local driver files), together with
   all other E branch material outside the selected directories. E's later
   integer-generation result is not part of this rank release.
4. **B merge.** The B branch head was merged to preserve its history. The
   resolved tree adopts the 53 B root modules in the rank closure (43 of which
   are new after the A merge), the three BDF cutoff updates, and the
   `RawKummer` import fix; these blobs equal the reference tree. Excluded from
   the tree are the 56 B root research/draft/test modules outside the closure
   (including `K28AB3ModTwoExact.lean`, localized pilot and residual-row
   studies, and localized audit modules), B's deletion of the main NonScalar
   tree, B's trailing-blank-line variant of `NonScalar/OrdinaryPiOn.lean`, and
   B's research documentation, logs, acceptance records, and untracked
   modules.
5. **BDF files.** `proof/K28BDFPrimePower.lean`,
   `proof/K28BDFQuadraticSelector.lean`, and
   `proof/K28BDFQuadraticZeroFree.lean` use B's versions from the E port.
   Those versions generalize the cutoff from the literal `200440` to arbitrary
   `T` while retaining the old `200440` theorems.
6. **`RawKummer.lean` conflict.** Main had a duplicated `import K28CompactRoot`
   and lacked the root-all import. B's version imports `RawRootAll`, imports
   `K28CompactRoot` once, and opens
   `Elkies28.K28CompactRoot.RawRoot`. The integration adopted B's substantive
   fix so that the required `RawRootAll` dependency is preserved.
7. **`NonScalar/OrdinaryPiOn.lean` conflict.** The only main/B difference was
   a trailing blank line. The main file was kept as the authoritative version.
   B's other modified main files `K28LargeRamifiedFactorCover.lean` and
   `RawLocal.lean` were content-identical between main and B.
8. **Lakefile.** Main had 9,633 globs and B had 9,774. B contributed 141
   additional registrations: 82 valid ones (29 RouteE/OAI patterns plus 53
   root files) were merged into the integration lakefile. The other 59 were
   excluded: 56 were B root research drafts/tests outside the rank closure, and
   three named untracked modules: `K28LocalizedMod2`,
   `K28LocalizedPrimeTransportAudit`, and `K28RankEndpointAudit`. B's worktree
   files `K28LocalizedMod2.lean`, `K28LocalizedPrimeTransportAudit.lean`, and
   `K28SmallRestrictionCertificate.lean` were not tracked and were not used.
   `jobServer = false` was not copied because this Lake version ignores it and
   it does not control job concurrency. The merged lakefile has 9,716 globs,
   including the new `K28Audit.Rank28`; `K28Audit.Rank28` is the default target.
9. **OAI/Route E provenance and license.** The common 1,080 OAI and 549 Route E
   files were compared with E's tree at `94d1bd37...`: every common file has
   identical content. B omitted `proof/OAI/LICENSE-OpenAI`; the exact file from
   E is now present. The OAI port's 77-file/105-hunk modification patch and
   provenance record are preserved under `docs/provenance/`. The license and
   modification notice audit is in [THIRD_PARTY.md](THIRD_PARTY.md).
10. **Final-tree comparison.** After the A, E, and B merges and the integration
    layer, every tracked file in the candidate tree is identical to
    `acb7a87963d4e5cd0684bb45b8718bf9b9c2e62c` except this audit report's
    updated merge-history text. In particular, the proof tree and Lakefile
    entries match the reference; the 14,582 tracked Lean files and the
    14,266-module audit closure are unchanged.

## Import and source invariants

The independent closure walk and registration check found:

- `proof/` in the candidate: 14,582 tracked Lean files (14,581 before
  `K28Audit.Rank28` was added);
- closure of `K28Audit.Rank28`: 14,266 modules; closure of the final theorem
  without the audit: 14,265;
- 0 missing non-external imports in the closure;
- 0 closure modules unregistered in the Lake globs;
- 0 literal Lake globs naming a missing file;
- all 1,080 OAI and 549 Route E files registered;
- 12,585 closure modules already present in main (9,605 root, 2,980 NonScalar),
  1,680 supplied through the A/E/B merges (53 root, 1,080 OAI, 547 RouteE in
  the closure), and 1 new audit module.

A comment/string-aware source scan of the 14,266-module closure found 26
keyword hits in 20 files, all in comments or docstrings; after removing
comments and string literals, 0 code occurrences remained for `sorry`, `admit`,
`native_decide`, new axiom declarations, `unsafe`, `implemented_by`, `extern`,
`skipKernelTC`, `trustCompiler`, and `run_tac`. The kernel-side `#print axioms`
and `assert_axioms_only` checks remain the authoritative acceptance test.

## Acceptance protocol

The final acceptance is performed on this candidate commit, not on any A, B, or
E worktree and not using their build products:

1. Start from a clean checkout of the candidate commit. Do not set `LEAN_PATH`
   to another repository. Do not copy project Olean files from any research
   checkout.
2. Use the locked `lean-toolchain` and `lake-manifest.json`; run only
   `lake exe cache get` for the official Mathlib cache, never `lake update`.
3. Run `lake build K28Audit.Rank28` and record the process exit code and the
   complete build log. This builds the 14,266-module closure from project
   sources.
4. Run `lake env lean -M 65536 -j 1 proof/K28Audit/Rank28.lean` against the
   built tree to capture fresh `#check`, `#print sig`, `#print axioms`, and
   `assert_axioms_only` output.
5. Save the candidate commit SHA, Lean/Mathlib revisions, toolchain and
   manifest hashes, command lines, exit code, complete signature, and axiom
   report in the acceptance bundle accompanying the merge request.

The acceptance bundle and its machine-specific build log are intentionally not
committed: they contain timings, paths, and `.lake` products and would make the
candidate depend on its own build output. Source, audit code, and reproducible
procedures are the tracked artifacts. No push, remote-main change, or force
push is part of this work; a formal merge request is prepared for the
maintainer's approval.

## Limitations and non-claims

- The release proves `rank_elkies28` and the audited ordinary row/mod-two-range
  inputs. It does not solve the complete ordinary class-number problem, exact
  ordinary class-group presentation, odd-primary index, or E's later stronger
  integer generation.
- The historical `dim W = 2` audit remains an earlier result, not a substitute
  for `K28Audit.Rank28`.
- The licensing notes in [THIRD_PARTY.md](THIRD_PARTY.md), including the
  pre-existing GPL-3.0 attribution and the central OAI modification record, are
  part of the release audit and should be reviewed before public redistribution.
