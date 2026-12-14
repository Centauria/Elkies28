# Bounded result: modular unit-row steps

## Exactly what is proved

`proof/K28ModularUnitStep.lean` proves determinant invariance for one elementary
row addition and for a finite chronological tape. Its engine-facing operation
is `R_dst <- R_dst - factor * R_src`, with distinct row labels. Two explicit
`2 x 2` and `3 x 3` examples check the actual replayed matrix as well as its
determinant. The 145-line source has SHA-256
`c5354c08beb58930228e63c941cef2aa280442fadf7f94ebfd4e190f6064d447`.

The module is registered as `K28ModularUnitStep` in `lakefile.toml`. The replay
entry is `replay.py`, using native Python 3.12 and only its standard library.
It redirects all Lean output into a caller-selected new private directory.

## Independent root replay

The final successful replay used

```text
.venv\Scripts\python.exe research/elkies28-rank/checks/K28GlobalIndex/KernelMinor/replay.py --out .scratch/k28-kernel-minor-root-review-20261214-0255
lake build K28ModularUnitStep
```

from `D:\Spaces\Lean\Elkies28`, with Python `3.12.14`.

- Direct `lake env lean -j1 proof/K28ModularUnitStep.lean`:
  UTC `2026-12-14T02:55:13.093422Z` to `02:55:19.738848Z`, return code 0,
  stdout 3212 bytes, stderr empty.
- Registered module build: UTC `2026-12-14T02:55:19.7725635Z` to
  `02:55:30.6798196Z`, return code 0. Lake reported `Built
  K28ModularUnitStep (5.0s)` and final success. Existing dependency oleans were
  reused; this was not a cold Mathlib build or a whole-project audit.
- The root read the raw `#print sig` and `#print axioms` output for all eight
  public theorems. Every axiom set is a subset of `{propext, Classical.choice,
  Quot.sound}`; `assert_axioms_only` also checked each one.
- A declaration-source scan found no `sorry`, `admit`, `native_decide`,
  `opaque`, `unsafe`, `implemented_by`, or custom `axiom`.
- The replay script did not measure peak RSS; no peak-memory claim is made.

The logs and plain-text receipts are under the private output above. No log,
JSON manifest, cache, compiled artifact or dependency version is committed.

Failed attempts are not successful receipts: the post-restart `python` command
was a WindowsApps stub and returned 9009 before starting Lean. The first new
`replay.py` used one too few path parents and raised `FileNotFoundError` while
computing the source digest after its Lean subprocess. The path was corrected;
the fresh final directory above is the complete replay receipt.

## NOT YET

This component contains no actual selected matrix or unit tape, no selected or
core determinant, no cofactor/pivot deletion sign theorem, no numerical global
index or complete odd-primary presentation, and no class-number or kernel
connector result. The separate deletion signs are documented in `README.md`,
not silently included in this row-addition theorem. It therefore does not close
the red ordinary-class-number/global-index node and changes no proof-flow
ledger status.
