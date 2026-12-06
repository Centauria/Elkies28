# Verification record

## Final exact-source run

`verification/final-status.tsv` records a fresh final check at 2026-12-06 UTC
of the seven critical modules from the exact packaged sources:

- `K28GlobalPrime`, `K28RootDatum`, `K28GeneralKummer`, `K28Column`,
  `K28Special`, `K28OrdinaryPresentation`, `K28OrdinaryAudit`;
- all seven raw compiler exit codes are `0`;
- the final presentation run has `#print sig` for `ordinaryPrime`, `ordinaryPi`,
  and `ordinaryPi_apply`;
- its raw output and `K28OrdinaryAudit.log` contain the original `#print axioms`
  results. Every reported set is a subset of `{propext, Classical.choice,
  Quot.sound}`.

All invocation commands used `elan run leanprover/lean4:v4.36.0`, private
`-o` outputs, `-j1 --tstack=400000`, and external `flock 9` on the required
`.scratch/dk-sw-layer-36/compile.lock`.

## Per-family fresh elaboration

`verification/status-summary.json` checks 816 raw success records:

- 1 recursive Pratt-checker module and 67 Pratt-certificate modules;
- 208 compact root-semantic modules (all 92,928 generic root columns);
- 465 original raw-column chunks;
- 68 aggregation-tree modules;
- the seven critical response modules listed above.

Raw compiler status files are `pratt-status.tsv`,
`compact-root-status.tsv`, `raw-status.tsv`, `tree-status.tsv`, and
`final-status.tsv`. Logs are under the corresponding `verification/*-logs/`
directories. The compact-root and final runs use the compact certificate path.
Raw chunk source strings did not change during the compactness replacement;
the aggregation tree and final modules were rebuilt subsequently.

`verification/axioms.json` parses 297 original axiom reports from these runs
and contains no unexpected axiom. The declaration-anchored scan
`verification/forbidden-scan.txt` is empty: no new `axiom`, `opaque`, `unsafe`,
`sorry`, `admit`, `native_decide`, `External.*`, or `implemented_by` declaration
was found. Docstrings and legitimate `#print axioms` commands do not trigger
that scan.

## Toolchain and hashes

`verification/environment.txt` records:

- Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`;
- the generated base LEAN_PATH from `.scratch/dk-sw-layer-36/source`, exactly
  14 entries, including vendored class-field theory and no `/opt` Lean/Mathlib;
- the three adopted accepted cache roots, which were **not rebuilt**;
- the read-only repository HEAD at the time of verification.

`SOURCE.sha256` covers all 816 final static Lean modules.
`DEPENDENCIES.sha256` covers the original `Columns.txt` and the directly adopted
accepted core/relation/full-matrix artifacts. Both hash checks passed without
including evolving console streams in either manifest.

## Replay

`replay.sh` checks both manifests and performs the declaration scan, then builds
the complete 816-module static DAG in dependency order in a fresh `REPLAY_OUT`.
It never uses the ambient `/opt` Lean or Mathlib. It enforces exactly 14 base
LEAN_PATH entries and serializes every compiler invocation with `flock 9`.

The replay script passed `bash -n`. A second end-to-end replay into a new output
directory was not run; the raw per-family fresh builds listed above are the
actual verification performed during this run. The final coordinator can replay
the static sources without regenerating data or relying on console receipts.

## Scope check

The verified declarations construct the actual full retained ordinary prime and
class map. They do not prove two-span generation, class-number, CSR row
relations, or integral kernel exactness. No rank inequality is used as a
replacement for any of those statements.
