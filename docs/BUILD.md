# Building and auditing the rank-28 release

This is a single Lake project rooted at the repository. The public acceptance
target is `K28Audit.Rank28`, which imports the final theorem and the three
principal ordinary/Route E inputs and checks their axioms.

## Requirements

- Lean 4.36.0, pinned by `lean-toolchain` as
  `leanprover/lean4:v4.36.0` (commit
  `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned by
  `lake-manifest.json` and fetched from
  `https://github.com/leanprover-community/mathlib4.git`.
- A filesystem with enough free space for the build directory. The complete
  dependency closure is **14,266 Lean modules**. In the delivery environment a
  comparable build produced about 152 GiB of `.lake` data, of which roughly
  82 GiB were project `.olean` files, 52 GiB Lake compiler setup JSON, 6 GiB C
  output, and the rest private data, ileans, and the Mathlib cache. Reserve at
  least 170 GiB free (200 GiB recommended) for a full default Lake build.
  Source files themselves are about 5.2 GiB for the generated NonScalar tree.
- For the final aggregate and consumer, B's observed per-process memory caps
  were 49–64 GiB; the Batch stage used eight workers with 49 GiB caps on a
  93.6 GiB machine. A machine with at least 64 GiB RAM is recommended for the
  terminal modules; do not run the build concurrently with another high-memory
  Lean build.

The official Mathlib cache is allowed and is the only external build artifact
used:

```bash
lake exe cache get
```

Do not run `lake update`, edit `lake-manifest.json`, or substitute a different
Mathlib revision. The repository's Lean sources must all come from the
candidate checkout; no Olean or source from another working tree may be used.

## Public acceptance command

```bash
lake build K28Audit.Rank28
```

This is the formal public target. It builds the complete source dependency
closure of `proof/K28Audit/Rank28.lean` from the project tree (using the pinned
Mathlib cache) and elaborates the audit module. `K28Audit.Rank28` is also the
`defaultTargets` entry, so a bare `lake build` selects the same target.

To print a fresh signature and axiom report from an already-built tree:

```bash
lake env lean -M 65536 -j 1 proof/K28Audit/Rank28.lean
```

This second command re-elaborates the audit source without replacing the
built Olean; it is useful for saving the `#print sig` / `#print axioms` text.
It does not replace the public `lake build` acceptance step.

`proof/K28Audit/All.lean` remains the historical audit of the `dim W = 2`
result and is not the final rank audit.

## What the audit checks

The whitelist elaborator is `assert_axioms_only` from
`K28Audit.AxiomCheck`. Its allowed set is exactly

```text
propext, Classical.choice, Quot.sound
```

`K28Audit.Rank28` checks:

- the exact type of `rank_elkies28` against the original curve and rational
  point group;
- `#print sig rank_elkies28` and `#print axioms rank_elkies28`;
- the same reports and `assert_axioms_only` for
  `ordinaryPiOn_0_133640`, `ordinaryRows_all`,
  `ordinaryRange_finrank_eq_twenty`, and
  `Elkies28.RouteE.hgen_routeE_unconditional`.

Axiom whitelisting is a command-time Lean check, not a source-text search. It
fails when an audited declaration depends on anything outside the allowed set,
including `sorryAx` or a new axiom.

## Resource control

Lake 5.0.0 has no `-j`/`--threads` option, and setting `LEAN_NUM_THREADS` does
not limit the number of independent Lake jobs. A normal `lake build` may start
many Lean worker processes. On a shared machine, limit concurrent Lean
processes with an external scheduler or wrapper, or use the delivery machine's
resource policy, rather than assuming a Lake flag limits jobs. Each Lean
process also accepts its usual `-j` and `-M` flags when invoked directly, but
those flags are not exposed by this Lake version for the whole build.

The generated tree was built by the delivery team in stages, with the Batch
stage alone taking about 8.5 hours wall time at eight workers and four threads
per job. A conservative serial or low-worker rebuild can therefore take tens
of hours. Build time is dominated by the 1,337 Batch and 1,337 BatchInterval
modules; the final route/target modules take about two minutes at low
parallelism once their dependencies are available. Plan the acceptance run as
a multi-hour job and do not interrupt it for partial results.

## Build products

`.lake/` is untracked and must not be committed. A full default Lake build
creates the historical task's IR/setup artifacts in addition to `.olean` and
`.ilean`. If the checkout disk cannot hold the peak, the untracked `.lake`
directory may be placed on a larger local drive before running Lake; never
commit it. No build product, log, or cache is part of the candidate commit.
