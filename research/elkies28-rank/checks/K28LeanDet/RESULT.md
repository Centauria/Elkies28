# Selected-row packed table: bounded runtime data certificate

## Actual result and strict scope

This component contains the **actual 92638 physical selected-row identifiers**
from `.scratch/k28-odd-primary-index/inputs/v2minor.ids`, with pinned input
SHA-256 `455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f`.
All identifiers are in `0…149154` and strictly increasing. The current packed
Lean representation is 2895 pages × 32 physical identifiers, each encoded as
six ASCII hexadecimal digits (192 bytes per page).

`PrototypeRowTable.lean` supplies `selectedRowAt`,
`selectedRowPageAt`, and actual `FullData.A`-restricted entries. There are no
unsafe declarations, `native_decide`, custom axioms, hidden theorem premises,
or placeholder proofs.

**Kernel theorem with sample bounds only:** `selectedRow_bound` covers
0, 31, 32 and 92637 by `decide +kernel`; their physical IDs are 0, 38, 39 and
149154. It is NOT an all-ID external-table proof. It determines neither the
square determinant nor `Nat.card(V/R)`.

**Exhaustive runtime table audit:** direct Lean table elaboration and linked
native execution both independently check all 92638 selected-row entries
against the exact external text stream, plus range/order. The executed native
table-only module is mechanically cut from the identical packed-data prefix,
not a different hardcoded model. This is a runtime authentication, not an
imported file axiom or semantic kernel theorem. No dependency on the removed
ByteArray design remains.

**Actual ordinary matrix audit:** four selected IDs (0,31,32,92637) are checked
through the real `FullData.A`, for every one of the 92638 columns, in the Lean
evaluator. Independent decoded support comes from current `Payload.lean` and
`Projection.lean`. The four support sizes are 21,24,19,3. This authenticates
actual row orientation and sparse indices; it is only four physical rows, not
all selected rows or a determinant certificate.

## One-command replay

From repository root, using public CPython 3.12:

```powershell
.\.venv\Scripts\python.exe -B research/elkies28-rank/checks/K28LeanDet/GeneratePrototypeRowTable.py --check all
```

Every subprocess exit and required marker is validated with a non-erasable
`require`, not a Python `assert` erased by `-O`. Artifacts and generated
C/olean/exe/logs stay in `.scratch/k28-selected-row-table-prototype`; that
private JSON generation receipt is deliberately not committed. The two tracked
public source files are `GeneratePrototypeRowTable.py` and
`PrototypeRowTable.lean`.  The input archive is reproducible from the public
`K28ActualClassNumber/ShortUnitIndex/input-data.zip`; replay uses the actual
`.scratch/k28-odd-primary-index/inputs/v2minor.ids`.

## Independent root replay receipt

Job `pwsh-75e7bdcc31a04c31` replayed the full generator/check chain from source
(using the existing actual input path as documented). It returned **0**, from
`2026-12-13T01:42:51.8146102Z` to `2026-12-13T01:45:15.1097702Z`. All four
ordinary `FullData.A` row checks passed; exhaustive table runtime checks passed;
linked native prefix checker passed 92638 records and page count 2895. The
compiled table's only new kernel theorem was the bounded four-index statement.
Raw axiom checks for table lookup, actual-matrix entries and that bounded
`selectedRow_bound` contain only `{propext, Classical.choice, Quot.sound}`.
Private replay text: `.scratch/k28-selected-table-root-01.txt`.

This component does not replace the independently reported pending production
`proof/K28SelectedRowLiteralData.lean` source; its all-ID kernel checking is a
separate job, not claimed by this bounded runtime-data component. Do not infer
SNF, all odd-primary structure, h=2^20, hrows/hpi or ordinary kernel equality
from any runtime check above. An abandoned higher-memory comparison-array
attempt and the superseded four-byte page version are not successful evidence.
