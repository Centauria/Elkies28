# Lean 4.36 migration of two bounded Elkies modules

## Scope

This package migrates `formal/ClassCountIndexReduction.lean` and
`checks/LowerBoundLocal.lean` to the project's fixed Lean 4.36 environment.
The two source changes were reviewed as minimal statement-preserving repairs:
removing now-duplicate backports, adapting set equivalence and
`multiplicity`/ramification APIs, and replacing transport/elaboration steps that
no longer succeed.  The complete before/after diffs are retained here.

The lower-bound endpoint remains exactly

```lean
theorem OMA.solution : 28 ≤ Module.finrank ℤ elkies28.Point
```

This is not the exact-rank equality.  The class-count declarations retain their
explicit arithmetic inputs; this package does not provide them.  In particular,
it does not prove the localized-class bound `g_S ≤ 13` or supply the final
`type_of% …rank_elkies28` adapter.

## Reproduction

From anywhere in the project, run:

```sh
research/elkies28-rank/checks/Lean36Migration/replay.sh
```

An unused project-local `.scratch/` output directory may be supplied as the
one optional argument.  The script refuses to overwrite existing receipts.
It uses Lean 4.36 through the explicit elan toolchain and derives `LEAN_PATH`
from `.scratch/dk-sw-layer-36/source` with the inherited value removed and
`/opt/mathlib` and `/opt/lean` fallbacks rejected.  It rebuilds only the two
named source files under the shared lock; it does not rebuild dependencies,
invoke `lake clean`, or use `.olean` files from the audit as delivered sources.

Migrated source hashes:

```text
5afaceee4241ac461b9d8d5cbc6dbc8049f9b299e05f2d32b380489b33cb5bb7  ClassCountIndexReduction.lean
6fb80dfb6c2ec43c61a202d4a9356492ef392cefd3c57fb94afb74d75d6c22bf  LowerBoundLocal.lean
```

The two unchanged pre-migration sources remain in the previous Git revision,
with hashes `5c8fe2dd…567ea0b2` and `8b7d3ca7…5d1ccf814a19`.
The original 4.36 failures and their log diagnostics should not be interpreted
as mathematical refutations.

## Checked result and remaining checks

The `receipts/` directory contains text-only records generated from these exact
tracked sources by the included script: environment, hashes, two compile logs,
and the exit-0 status table.  The logged `OMA.solution`, `cert28_valid`,
`rank28`, the migrated ramification and coordinate-transport declarations, and
the class-count exports report only `propext`, `Classical.choice`, and
`Quot.sound`.

These two module builds do **not** constitute a fresh replay of
`RealSignClosure`, the whole Elkies import graph, the totally-real ERH project,
or the formal-conjectures final target.  Those remain separate verification
work; no staged compiler products are included.
