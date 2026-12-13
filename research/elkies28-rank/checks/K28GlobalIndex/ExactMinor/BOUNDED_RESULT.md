# Bounded signed FullData column: current-source Lean certificate

**PARTIAL: one actual finite column relation is checked in Lean; support
completeness, global index, odd-primary presentation and the ordinary class
number are NOT proved here.**

## Exact result

`proof/K28BoundedColumn.lean` uses the actual selected physical row indices
`8053` and `149154` (selected slots `6086` and `92637`). It stores two large
primitive coefficients once and evaluates their actual packed signed entries at
retained column `92637`, whose raw code is `92944`.

- `boundedColumn` proves the two-term signed contribution equals the exported
  primitive denominator times actual row four at that column.
- `supportSubset` proves only `{6086,92637} ⊆ columnSupport ...`. An earlier
  attempted singleton equality was false: the first row is nonzero too.
- `column92637_relation` still explicitly requires the finite-support equality
  `hfull`. It is not an unconditional global primitive row relation.

`K28PrimitiveIntSupport.lean` provides the generic full-support checker,
complete-column sum and projection from actual packed rows. The added public
`row_support_eq_of_coverage` is the restricted-interface form of the existing
actual row-support theorem. `K28SelectedColumnRelation.lean` similarly packages
the full vector relation under an explicitly conditional `Evidence`; it does
**not** discharge its `checked` or `support` premises.

## Current-source replay

From the repository root, with Python 3.12 (no packages, no uv, no WSL):

```text
python -B research/elkies28-rank/checks/K28GlobalIndex/ExactMinor/replay_bounded.py INPUTS ACTUAL_MATRIX NEW_SCRATCH_DIR
```

`INPUTS` must contain `v2minor.ids`, `inact64.ops` and
`dixon-extra4-full.cert` from the delivered matrix input archive; the matrix
is the independently checked `actual.sparse`/`source.sparse`. OUTPUT must be
new under `.scratch/`; logs and decoded sparse files stay private. No JSON,
binary, cache or log is a source input or Git deliverable.

The replay independently decodes current `FullData/Payload.lean` and
`FullData/Projection.lean`, compares every canonical sparse entry, runs
`ExportPrimitive.replay_certificate`, then separately runs
`GlobalWitness.verify_relation`. Only after both all-column relation replays
does it emit `K28BoundedColumn.lean.in` and invoke `lake env lean -j1`.
This checks the full primitive identity **outside Lean**, but only the emitted
two-term column equation **inside Lean**. Do not conflate these boundaries.

Native CPython 3.12.14, Windows x86-64, pinned Lean 4.36.0 and Mathlib:

```text
python -B .../K28BoundedColumnProof.py --data .scratch/k28-odd-primary-index/inputs \
  --matrix .scratch/k28-odd-primary-index/inputs/source.sparse \
  --out .scratch/k28-bounded-public-replay-02/generated
```

Exit 0. Current-source comparison: 149,155 rows, 92,638 columns, 2,848,019
nonzeros. Tape replay: 1,425,533 additions, 9,954 residuals, 78,262 nonzero
coefficients, primitive gcd 1. Independent whole-column check: gcd 1 and
`78,262` nonzeros; no determinant/class-number assertion enters this computation.
Fresh direct compilation of the generated two-entry source also exited 0.

The source generator outputs the exact public template, including its support
subsets and explicit support premise, rather than a narrower or stronger
unreviewed handwritten variant. The original huge determinant literal remains
only in the generated Lean definition, not in every incidence term.

## Lean verification and axioms

`LEAN_MEMORY_LIMIT=4096 LEAN_NUM_THREADS=1 lake build K28BoundedColumn`
succeeded after compiling the current support interface, 2026-12-13. Axiom
checks are parsed from the actual compiler output: all public
`K28BoundedColumn.supportSubset`, `column92637_relation`, `boundedColumn`,
and generic `K28PrimitiveIntSupport`/`K28SelectedColumnRelation` conclusions
use only `{propext, Classical.choice, Quot.sound}` (or a subset).

Run the direct generated-source check or `lake build K28PrimitiveIntSupport
K28SelectedColumnRelation K28BoundedColumn` to collect #print signatures and
raw #print axioms as well as `assert_axioms_only`. Wider project builds were
not claimed as fresh complete-project compilation.

## NOT YET

1. No unconditional support equality for the whole primitive vector, and no
   numerical `Nat.card (V ⧸ R) = 2^20` inside Lean.
2. No Lean full Smith/invariant-factor or all-odd-primary presentation.
3. No genuine fundamental-unit pair, regulator, unconditional ordinary class
   number, or actual `Nat.card (V ⧸ R) = Nat.card C` equality.
4. No new unconditional kernel equality: ordinary row relations and
   surjectivity (`hrows/hpi`) remain separate inputs.
