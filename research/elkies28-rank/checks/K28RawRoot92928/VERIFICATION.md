# Verification record

## Authoritative run

The authoritative run is `verification/full/`. Earlier files in `verification/out`, `verification/out2`, `verification/logs`, `verification/logs2` and `verification/C15360.original.lean` are prototypes, not final receipts. In particular, a direct-primality `decide` experiment was killed, an inline-`let` sharing experiment exceeded heartbeats, and two assembly-output/proof drafts were corrected before their successful retries. None of those experimental declarations is imported by the final run.

The final run has exactly 377 distinct successful entries in `verification/full/status.tsv`. There are no failed entries and no duplicate modules. `tools/finalize.py` rejects missing/extra outputs, missing modules, duplicate statuses, wrong report counts, `sorryAx` and every unexpected axiom. Source declaration scans are anchored at declaration beginnings, not words in documentation.

The first 60 raw blocks retain independently generated arithmetic proofs byte-for-byte after their successful compilation. Starting at raw position 15360, namespaced helper declarations share primality, conductor and `c1`-nonzero proofs inside each block. This reduced local elaboration time without introducing any new premise. Helper namespaces are distinct across blocks.

## Counts and raw output

The 1,485 allowed axiom reports break down as:

- 9 reports for the generic constructor;
- `4 * 363 = 1452` reports for raw blocks (original indexing, original raw root, norm, inertia);
- 11 reports for group indexing;
- 6 reports for the full raw family;
- 7 reports in the expanded-signature audit.

`verification/full/logs/` is the original Lean output for the successful runs. `verification/full/axioms.json` is a derived index; trust the raw logs first. `verification/full/Logs` is not a replacement for `status.tsv`, whose compiler exit codes were captured directly. UTC timestamps and elapsed seconds are unedited.

`verification/full/environment.txt` records the 14-entry generated base `LEAN_PATH` and adopted dependency paths. The vendored class-field theory path is included. No `/opt/lean` or `/opt/mathlib` path is used. Lean's raw version output names `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

## Replay details

`replay.sh`:

1. checks static source hashes and determinism of the generated data against the canonical, read-only `Columns.txt`;
2. regenerates the exact pinned base path and rejects any `/opt` substitution;
3. compiles every listed source with `lean -j1 --tstack=400000` under external `flock 9` on `.scratch/dk-sw-layer-36/compile.lock`;
4. removes and rewrites each target `.olean` before compilation and stops on the first nonzero compiler status.

Run it with a fresh absolute `REPLAY_OUT`. Resume is deliberately opt-in. During development a bounded batch held that same lock while running separate serial Lean invocations; it used no nested lock. The default remains one lock acquisition per module.

Finally:

```bash
python3 tools/finalize.py
sha256sum -c DEPENDENCY.sha256
```

The source and dependency manifests cover original source bytes and adopted artifacts. `verification/full/artifacts.sha256` covers only final `.olean` files, never an evolving log. The final artifact map records 377 files.

## What was not verified

No full clean second replay was run after the successful sequential first replay. The individual successful compilations were fresh at their recorded times; the supplied `replay.sh` is provided for independent clean replay. The 17 special `j` columns were not constructed here, and no empty-column enumeration, mod-two generation theorem, principal row production or integral kernel equality was attempted. The 1,485 reports therefore certify exactly the raw-root family described in `README.md`, not the complete class presentation.
