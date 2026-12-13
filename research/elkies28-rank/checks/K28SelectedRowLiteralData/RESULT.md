# Selected-row literal data: bounded component PASS

## Constructed data, not an index theorem

`proof/K28SelectedRowLiteralData.lean` supplies the existing signed
`FullData.A` with 92,638 explicit strictly increasing physical row IDs. Its
public finite selection, finite-list membership and `selectedMatrix_apply`
bridge are actual kernel-checked statements, not an assumption structure.
There is no new class-group, determinant, finite-index or ordinary-generation
hypothesis. All 1,448 packed pages and 363 scan blocks are recomputed by Lean.
The nine public declarations each have embedded `#print sig`, raw
`#print axioms`, and `assert_axioms_only`. The raw output uses only the allowed
`propext`, `Classical.choice`, and `Quot.sound`.

The complete source is 5,546 lines and 789,921 bytes, SHA-256
`2a7ab0e682db9b098a4b9562ae8be26e24a34afe272505a0ea3505054d3b3594`.
The input K28ROWS1 file is the existing private selection certificate, SHA-256
`455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f`.
No giant coefficient vector, uncompressed matrix, output JSON or log is added.

## Replay authority

The root's final whole entry-point replay was `pwsh-728f713fa97b4601`, from
`D:\Spaces\Lean\Elkies28`, UTC 2026-12-13T03:25:35.8520486Z to
03:29:31.9553363Z, return code 0. Under WSL the command was:

```text
PATH="/mnt/c/Users/centa/.elan/bin:$PATH" \
LAKE=/mnt/c/Users/centa/.elan/bin/lake.exe \
PYTHON="/mnt/d/Spaces/Lean/Elkies28/.venv/Scripts/python.exe" \
research/elkies28-rank/checks/K28SelectedRowLiteralData/run_selected_row_audit.sh
```

This ran the same fixed Lean 4.36.0/Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
Windows toolchain. It regenerated every page, independently parsed all numbers,
proof-block coverage, dispatcher endpoints, guards and axiom commands, then ran
the direct leaf elaboration in 190.17 s and two small probe consumers. It did
not accept a cached `.olean` for the new file. The earlier direct Windows build
`lake build K28SelectedRowLiteralData K28SelectedRowLattice` returned 0,
UTC 2026-12-13T03:03:03.0709374Z–03:06:18.3874959Z, and root's direct all-nine
importing axiom audit also returned 0; direct peak working set was
4,487,426,048 bytes. WSL's timer is only the Windows/WSL process boundary, so
its misleading 1792 KiB is deliberately not reported as Lean peak RSS.

Earlier failures `pwsh-fe8aaf23202a4db3` (wrong WSL `/d/...` path) and
`pwsh-12e0a2d57a324469` (unresolved bare `lake`) were packaging mistakes before
Leaf Lean ran, not accepted proof receipts. They led to explicit executable and
timer overrides in `run_selected_row_audit.sh`; the exact script parameterizing
the same successful commands is committed. A partial earlier replay with an
extra temporary trace line likewise did not replace the full source build.

`lake build K28SelectedRowLiteralData K28SelectedRowLattice K28CyclicIndex`
passed UTC 02:41:35.2050807Z–02:45:07.2220783Z with 18,289 jobs. Imported
fixed-version artifacts are cached; that count is not a fresh all-repo audit.
The project red nodes are therefore unchanged.

## NOT YET

This component does **not** prove a nonzero selected determinant, any selected
primitive relation, `Nat.card (V ⧸ R)`, full odd-primary presentation, actual
ordinary class number, `hrows`, `hpi`, or the conditional kernel equality. It
does not import the primitive `c,d` vector or any exact/core determinant. The
latter remain separate arithmetic inputs requiring their own certificate and
verification. This component must not be called `rank_elkies28` progress.
