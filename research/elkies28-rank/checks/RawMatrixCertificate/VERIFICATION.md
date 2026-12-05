# External-source matrix certificate package

This is a **third revised element of the commit plan**: the external machine's actual
Lean proof sources are included here, not merely summarized.

## What is now in the project’s tracked area

`src/` contains all 1351 `.lean` files from the independently replayed
`SOURCE_COMPLETE` tree, preserving relative paths, including hierarchical modules
such as `FullData/*` and `KrylovData/*`. This totals 475,755,197 bytes (about 456 MiB).
These are source texts, not Windows `.olean` files. Every one was checked against
its `own-replay` input SHA-256 immediately after copying, and both endpoints
`DirectFinalProof.lean` and `DirectExportAudit.lean` were compared byte-for-byte
with the original Linux replay inputs.

The Windows reports remain separated under the original review area. The local
Linux behavior is different: `own-replay/replay_driver.py` reads those source texts
and freshly elaborates them using this VM's Lean 4.36. Its `results.jsonl` retains
1351 `fresh_compile=true` entries and 1351 exit code 0 records. `SUCCESS.json` and
`1351-DirectExportAudit.stdout.log` are retained here to make this explicit.

## Reproduction / no hidden cache

`bash replay.sh` is an **optional hours-long full rebuild**. It fixes the pinned
Lean 4.36 path, explicitly excludes old `/opt` fallbacks, and invokes the adapted
`replay.py` on this directory's `src/`. `tools/build_lean_graph.py` is kept as the
source parser. No Windows objects are read or trusted.

Choose a new `REPLAY_OUT` each time. The driver refuses to reuse an existing log
manifest rather than silently substituting a cached replay. The 1351 fresh
compilations already verified on this VM are reused as a **checked existing receipt**,
not re-recounted as new runs from this adoption.

The recorded endpoint is a raw matrix lower bound `92618 ≤ (FullData.A.map ...).rank`,
with standard foundations `{propext, Classical.choice, Quot.sound}` in its 19 export
axiom reports. This does not establish dedekind/class-field generation, `g_S≤13`, or
`finrank ℤ elkies28.Point = 28`.

Earlier large archive containers are no longer at repository root. The retained
`SOURCE_COMPLETE` texts are nevertheless now proper project source material rather
than ignored backups. No corresponding `.olean`, zip archive, or full build tree is
part of this package.
