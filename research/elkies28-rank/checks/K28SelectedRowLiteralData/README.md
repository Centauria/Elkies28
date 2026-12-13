# Selected literal rows

`proof/K28SelectedRowLiteralData.lean` defines 92,638 increasing, zero-based
physical row IDs for the existing `FullData.A : Fin 149155 → Fin 92638 → ℤ`.
Its API is `selectedLiteral : Fin 92638 → Fin 149155`, with strict monotonicity,
injectivity, list membership/getElem, and `K28SelectedRowLattice` aliases.
It **does not** imply a nonzero determinant, Smith certificate, class number,
or global index. The external selection certificate is
`.scratch/k28-odd-primary-index/inputs/v2minor.ids`; Lean does not read that file.

## Exact encoding and verification

- 1,448 literals, each 64 little-endian 18-bit slots (1,152 bits), encode all
  IDs; the final unused slots are zero. A balanced dispatcher decodes pages.
- 363 `decide +kernel` blocks (362×256, last 222) prove bounds and adjacent
  order. Explicit `FlatLead.scan_join` proofs cover exactly `[0,92638)`.
- `selectedRow 92637 = 149154`; `selectedRow 92638 = 0` is only the out-of-range
  default, not an identity in the public finite selection.
- No `native_decide`, `unsafe`, new axioms, or `Fin.ofNat` is used.

Before the additional public `length/getElem/matrix` axiom locks were
generated, the same all-row kernel proof returned Lean exit 0 in
**192.0533913 s**, job `pwsh-9d556397ea8e4ab0`. The root also ran
`lake build K28SelectedRowLiteralData K28SelectedRowLattice K28CyclicIndex`
on that all-row source: exit 0, 2026-12-13T02:41:35.2050807Z–
02:45:07.2220783Z (18,289 jobs). These runs checked the same pages/blocks;
their earlier byte hash is recorded in the private archive. The final
generated source with all nine locks is replayed by the single command below.

```sh
LEAN_ELAPSED=1 lake env lean proof/K28SelectedRowLiteralData.lean
```

Raw `#print axioms` and `assert_axioms_only` cover nine public declarations:

```text
checkedAll: [propext, Quot.sound]
selectedRow_lt: [propext, Quot.sound]
selectedValues_length: [propext]
selectedLiteral_getElem: [propext, Quot.sound]
selectedMatrix_apply: [propext, Quot.sound]
selectedLiteral_strictMono: [propext, Classical.choice, Quot.sound]
selectedLiteral_injective: [propext, Classical.choice, Quot.sound]
selectedLiteral_mem_row: [propext, Quot.sound]
selectedLiteral_apply: [propext, Quot.sound]
```

`lake build K28SelectedRowLiteralData` also returned 0 (18,279 completed jobs,
leaf 200 s, direct wall 209.4643228 s) and produced the `.olean`; cached replay
completed in 9.0219793 s. Imported `KernelNegative.lean` returned 0 in 15.6726915 s.
Live `PeakWorkingSet64` reached 4,487,426,048 bytes (background PID 10964).
The regenerated source is 5,546 lines, 789,921 bytes, SHA256
`2a7ab0e682db9b098a4b9562ae8be26e24a34afe272505a0ea3505054d3b3594`.
The full replay including its new embedded signature/raw-axiom commands was job
`pwsh-728f713fa97b4601`, UTC 2026-12-13T03:25:35.8520486Z–03:29:31.9553363Z,
exit 0, leaf Lean 190.17 s. It independently regenerated all source bytes and
parsed all 92,638 values, every kernel block, the nine signatures, and their raw
axiom reports. The extra commands alter no arithmetic data or declaration.
A direct importing `#print sig/#print axioms` replay of all nine declarations
returned RC0 (see the private root receipt). No source page, block, or selection
was changed by the three extra assertion lines.
The input hash is `455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f`.
Commit at generation was `70b598907dd3a3171bffd9cb044a5ec939b6e9b0`; the
module is new working-tree content, not an assertion that this commit contains it.

## Reproduce

Run from the project root (not `proof/`):

```sh
python3 research/elkies28-rank/checks/K28SelectedRowLiteralData/GenerateSelectedRowData.py
python3 research/elkies28-rank/checks/K28SelectedRowLiteralData/VerifySourceLiteral.py
lake env lean proof/K28SelectedRowLiteralData.lean
lake build K28SelectedRowLiteralData
lake env lean research/elkies28-rank/checks/K28SelectedRowLiteralData/TagBoundaryProbe.lean
lake env lean research/elkies28-rank/checks/K28SelectedRowLiteralData/KernelNegative.lean
```

Or use `bash run_selected_row_audit.sh` from anywhere (override `PYTHON` if needed).
The root's final actual replay was job `pwsh-3d7d6b3adfc84210`, UTC
2026-12-13T03:17:14.2715132Z–03:21:15.5252371Z, exit 0. WSL used the explicit
Windows Python 3.12 and `lake.exe` path, repeated the generator plus independent
literal parsing, executed the leaf Lean file in 191.90 s, and passed both small
probe files. This was a fresh process, not a cached `.olean` acceptance; its
timer reports only the Windows-to-WSL boundary, not a genuine peak Lean RSS.
The earlier direct Windows process reaches about 4.49 GB working set. Later
script substitutions only parameterize the already-used executable/timer paths.
The existing `lakefile.toml` glob `K28SelectedRowLiteralData` is retained before
`K28SelectedRowLattice`; no imports or further production globs were changed.

`VerifySourceLiteral.py` does not import the generator. It calls only
`SelectRows.read_ids`, strictly parses all packed decimals and balanced dispatch,
checks all 92,638 values/order, zero padding, input authority hash, every endpoint,
contiguous scan coverage, and literal guards. The public API test separately checks
`Fin.castSucc/succ` handling and the dependent `List.getElem_ofFn` proof.
`KernelNegative.lean` contains small false-endpoint controls, not a numerical result.

All consumed logs, JSON, and exploratory probes are archived under
`.scratch/k28-selected-row-literal-archive/`. The archived `verification.json`
records job IDs and timings, including the initial unknown-target attempt
`lake build Elkies28.K28SelectedRowLiteralData`; the registered bare target is
`K28SelectedRowLiteralData`. No archived partial diagnostic counts as the full
public compile: the checked public command above is the authority.
