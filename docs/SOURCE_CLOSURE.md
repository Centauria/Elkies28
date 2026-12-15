# Source and import closure

The integration branch `integration/elkies28-rank28` starts from the reviewed
`origin/main` commit `e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb`. It keeps the
ordinary non-scalar tree from that commit as the authoritative source and adds
only the localized/ordinary, analytic, and audit sources needed for the rank-28
result.

## Counts

- `proof/` contains 14,582 tracked Lean files in the integrated candidate
  (before the final commit: 14,581 plus the new audit file).
- The public target `K28Audit.Rank28` has a dependency closure of **14,266**
  Lean modules, including the audit module itself. The final theorem
  `K28RouteEUnconditionalRank` without the audit has a closure of 14,265.
- The tracked Lean files break down as:
  - 3,267 files under `proof/NonScalar/` (plus `Columns.tsv`, 3,268 files
    total);
  - 1,080 files under `proof/OAI/` plus `LICENSE-OpenAI`;
  - 549 files under `proof/RouteE/`;
  - 9,686 root-level proof modules (including all `K28Audit/*` modules).

Of the 14,266 modules in the audit closure:

- 12,585 are already present in `origin/main`: 9,605 root modules and 2,980
  `NonScalar` modules;
- 1,680 are files newly supplied relative to `origin/main`: 1,080 `OAI`, 547
  `RouteE`, and 53 root modules from B's audited development;
- 1 is the new `K28Audit.Rank28` module.

The 316 tracked Lean files outside the audit closure are not built by the
public target. They include the historical `dim W = 2` audit modules, 287
`NonScalar` files not reachable from the final consumer, 27 root modules
retained from main for separate audits, and two Route E modules
(`RouteE.CoveragePilot`, `RouteE.TreeMembership`) included with the port but
not imported by the final theorem. No unrelated B research drafts, local
experiments, or untracked files are included.

## Import checks

An independent import walk over the candidate tree checked:

- no missing non-external imports in the 14,266-module closure;
- no closure module is absent from the Lake `globs` registration;
- no literal Lake glob names a missing source file;
- all 1,080 OAI and 547 imported Route E modules are tracked under `proof/`;
- the 53 B-only root modules used by the closure are exactly the declared ones
  listed in `docs/AUDIT_REPORT.md`;
- the original `elkies28` definition occurs only once, in
  `proof/LowerBoundLocal.lean`, and the final theorem uses its original
  `EllipticCurveRank.WeierstrassCurve.elkies28.Point` type.

The old `K28Audit.All` and its `dim W = 2` components remain present as a
historical audit. They do not replace `K28Audit.Rank28`, and the final target
does not depend on the old aggregate audit.

## Why the tree is not regenerated

The 3,268-file `proof/NonScalar/` tree is large (about 5.2 GiB). Its source is
the reviewed `origin/main` commit. Re-generating it, or importing B's copy of
the same tree, would duplicate data and could silently change the object hashes
of the certificates. The integration therefore checks the generated sources
directly and does not run the generation pipeline. Build artifacts and
regenerated source are not committed.

The `K28Proof` Lake library registers the complete needed tree with explicit
root/pattern globs. The authoritative `NonScalar.*` glob and the Route E/OAI
globs are retained, while B's registrations for untracked experimental modules
were removed.
