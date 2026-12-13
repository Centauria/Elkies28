# Compact literal sparse incidence: bounded PASS, global/index/class number NOT YET

## Public declarations and exact scope

`proof/K28CompactColumnIncidence.lean` adds the real data constructors
`SparseIncident`, `sparseTermValue`, `sparseIncident_asTerm`, `sparseIncidentOK`,
`sparseColumnOK` and the following theorems:

```lean
sparseIncidentOK_sound {q : Nat → Int} {column : Nat} {e : SparseIncident} :
  q e.slot ≠ 0 → sparseIncidentOK column e = true →
    K28PrimitiveIntSupport.termOK q column (sparseIncident_asTerm q e) = true

sparseColumnOK_block {q : Nat → Int} {column : Nat} {det : Int}
    {es : List SparseIncident} :
  sparseColumnOK q column det es = true →
    blockOK q column (es.map (sparseIncident_asTerm q)) det = true
```

The central signature below retains the real `FullData.A`, selected IDs and the
explicit complete-support premise; it is not a numerical cardinal theorem:

```lean
compact_column_relation {q : Nat → ℤ} {column : Fin 92638} {det : ℤ}
    {es : List SparseIncident} (h : sparseColumnOK q column det es = true)
    (hfull : (es.map SparseIncident.slot).toFinset =
      columnSupport 92638 q (actualA · column)) :
    ∑ slot : Fin 92638, q slot.val * selectedMatrix slot column =
      det * FullData.A ⟨4, by decide⟩ column
```

Every coefficient is checked nonzero explicitly. A nonzero signed matrix field
alone is insufficient: `SmallTests.lean` checks the false `termOK` of an actually
sound decoded incidence with zero `q`. Two sign controls are also kernel
replayed. Exact target arithmetic remains Lean `Int`; there is no floating
point, probabilistic prime, or trusted arithmetic normalization in the bridge.

Each of the three new theorems has raw `#print axioms` output and is locked by
`assert_axioms_only`: exactly `[propext, Classical.choice, Quot.sound]`.
There are no declaration keywords `sorry`, `admit`, `native_decide`, `opaque`,
`unsafe`, `implemented_by`, or user axioms in this production module.

## Direct replay

Fixed execution image: repository `.venv/Scripts/python.exe`, Python **3.12.14**;
Lean **4.36.0**; Mathlib **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**.
Toolchain and `lake-manifest.json` unchanged. No freshly downloaded dependency.

One near-equivalent directly replayable sequence (with Lean environment variables
set as in `replay.sh`) is:

```sh
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28CompactColumnIncidence/replay.py
LEAN_MEMORY_LIMIT=6144 LEAN_NUM_THREADS=1 lake env lean -j1 proof/K28CompactColumnIncidence.lean
LEAN_MEMORY_LIMIT=6144 LEAN_NUM_THREADS=1 lake env lean -j1 research/elkies28-rank/checks/K28CompactColumnIncidence/SmallTests.lean
```

The actual three-stage wrapper used the same `.venv/Scripts/python.exe` interpreter
(without `-B`), `LEAN_MEMORY_LIMIT=6144` and `LEAN_NUM_THREADS=1`, with each output
redirected to a distinct private log. Its commands/exit codes are:

| Stage | Private output | Exit |
|---|---|---:|
| Python | `.scratch/k28-compact-column-python-01.txt` | 0 |
| main raw sig/axioms | `.scratch/k28-compact-column-build-08.txt` | 0 |
| zero coefficient/sign control | `.scratch/k28-compact-column-small-09.txt` | 0 |

Root replay `pwsh-b94980d957ae440b`: UTC
2026-12-13T17:02:46.3920165Z–17:03:30.8683900Z, **44.4663181 s**, all three RC=0.
The same root inspected `.lake/build/lib/lean/K28CompactColumnIncidence.olean`
after a successful `lake build K28CompactColumnIncidence`; it is private build
output and not committed. The fresh main compilation is `PWsh-4637999b607640ed`
with `MAIN_RC=0`, but its subsequent still-broken tiny negative control returned
1 and therefore that wrapper is not used as the final all-pass receipt.
An all-pass receipt does not claim a cold rebuild of Mathlib or the repository:
input `.olean`s were accepted from the pinned existing cache; the main declaration
and small tests were genuinely elaborated. No whole-process physical peak is
asserted for this component.

The single POSIX-style script is `replay.sh`. Its Python selector accepts
`PYTHON`; its unprefixed `python3`/bare-python attempt returned **9009** when the
PATH command launcher was unavailable. This was repaired, not relabeled as success.
The arithmetic control itself has `COMPACT_SIGNED_CONTROLS_PASS; not FullData and
not support completeness`; it does not substitute for either Lean stage.

## Independent review observations

- `List.foldl_map` is not `List.sum`; the implementation uses `List.sum`.
- Local nonzero terms show only a support subset, never completeness. The central
  equality retains the exact `columnSupport` premise; associated global count
  machinery stays in `K28PrimitiveIntSupport.support_complete`.
- If a `q=0` premise is dropped, `sparseIncidentOK_sound` would be invalid even
  for a nonzero source field. Its premise is deliberately present in `#print sig`.
- Omitted/duplicated data is not accepted by the positional `termOK` decoder or the
  ordered-list requirement. A count still has to certify global completeness;
  this file does not assert it.

## NOT YET, separate external work

No `q = c_B` coefficient payload, all-column sparse total, nonzero selected
minor determinant or strict minor bound is instantiated here. No new
`Nat.card(V/R)`, odd-primary presentation, real ordinary class number, `hrows`,
`hpi`, integral-kernel equality or unconditional ordinary exactness follows.

At UTC 2026-12-13T16:41:50Z, an independent actual full-core FLINT
`fmpz_mat_det_modular_given_divisor(..., proved=1)` replay was started privately
as `pwsh-d0e9844ae157482a`, using the explicit full core, primitive/Bézout payload,
old modular receipt, row/column labels, the genuine FLINT 3.6.0 DLL directory and
this source's output. Earlier `.scratch/k28-index-determinant/` same-source runs
are not relabeled as that new result. The run has no premature arithmetic receipt
in this component. It is not counted as a second independent algorithm or a Lean
proof; if/when complete its replay boundary and output must be checked against
`K28GlobalIndex/ExactIntegerMinor/QuotientCheck.py` and those existing scripts.

The proof-flow red nodes are intentionally unchanged.
