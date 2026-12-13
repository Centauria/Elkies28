# K28ActualSupportCount — bounded result, NOT numerical global index

## Base and arithmetic result

Branch: `local/k28-odd-primary-index`, base main
`de48962e4b8bc27e00208b98b5d31e635f6d30c3`; this component's preceding
compact checker is `ef1892a372a53aea6ed08e10cbda19899a8573e6`.
Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The existing toolchain and lake manifest are unchanged.

**Closed:** two unconditional Lean results in
`proof/K28ActualSupportCount.lean`, using the real signed `FullData.A`,
`selectedLiteral`, `actualA` and `K28PrimitiveIntSupport.columnSupport`.
They remove repeated literal row support verification from the global-support
step. Theorem statements rather than an application with omitted arguments:

```lean
∀ slot < 92638,
  (rowSupport 92638 (actualA slot)).card =
  (rowProject (selectedLiteral ⟨slot, hs⟩)).length
```

and, for arbitrary `q : Nat → Int`, term lists and row counts,

```lean
(∀ j < 92638, blockOK q j (ts j) 0 = true) →
rowCountsCorrect q rows →
(∑ j ∈ Finset.range 92638, (ts j).length =
  ∑ i ∈ Finset.range 92638, if q i = 0 then 0 else rows i) →
∀ j : Fin 92638,
  (((ts j).map sparseTerm).map Prod.fst).toFinset =
  columnSupport 92638 q (actualA · j)
```

The second feeds the already independent compact signed-column relation, not
a whole integer-kernel identity. Coefficients are never demanded nonzero when
they are actually zero outside that row list; in each represented local entry
they must be nonzero. The total counts are proven on all 92638 coordinates.
No `exists n` is substituted for an actual arithmetic count.

Both new theorems' raw `#print axioms` reports contain exactly
`propext, Classical.choice, Quot.sound`; raw `#print sig` outputs and
`assert_axioms_only` are in the receipt referenced below. `SmallTests.lean`
explicitly kernel-evaluates the first selected raw row's projected entry count
as `21` (its ordinary retained support count is a different quantity after the
projection audit). This is a private-property scalar fixture, not a sampled
substitute for 92638 columns. The code uses no `native_decide`, no source export assumption and no
unverified scalar equivalence switch.

## Replayed by the root

Run from the real repository with the pinned uv runner, not a Python package
that substitutes for M4RI or matrix arithmetic:

```text
uv run --frozen --no-sync python -B research/elkies28-rank/checks/K28ActualSupportCount/replay.py --root . --lake lake --out .scratch/k28-support-count-bounded-04
```

Wrapper command: PowerShell:

```text
uv run --frozen --no-sync python -B research/elkies28-rank/checks/K28ActualSupportCount/replay.py --root . --lake lake --out .scratch/k28-support-count-bounded-06 *> .scratch/k28-support-count-bounded-06.txt
```

Individual source, build, and small-tests receipts are exclusive-create files
under that directory; the wrapper log is retained as the same untracked path.
Fresh final output is `.scratch/k28-support-count-bounded-06`; replace both
`04` path occurrences in the printed commands above with `06` for that run.
The direct main compilation UTC interval is
2026-12-13T18:55:03.765962+00:00 -- 18:55:34.643553+00:00, RC0.
The registered consumer build interval is
18:55:34.643553+00:00 -- 18:55:59.383237+00:00, RC0.
The kernel small test interval is
18:55:59.383735+00:00 -- 18:56:21.320184+00:00, RC0.
The reported main direct-child PSAPI peak is `13.4140625` MiB; it is not a
machine-wide peak. Lean `-j1`, LEAN_MEMORY_LIMIT=6144 MiB,
LEAN_NUM_THREADS=1, all three stderr files zero bytes. This is a newly compiled
source with existing imports from installed previous build caches, not a
cache-cleared cold all-repository build.

Earlier private output directories `01`--`05` are retained **failed** attempts
(simp/rw elaboration differences and then small-test namespace/fixture fixes).
They did not yield valid theorem statements; in particular an error carried
`sorryAx` and the axiom lock correctly rejected it. They are not cited as
successful certificates. Old private directories are not stageable outputs.

## NOT YET and dependency boundaries

- The complete primitive coefficient data have not been generated through the
  new compact checker in Lean. No numerical `Nat.card (V ⧸ R) = ...` follows.
- Entire odd-primary/Presentation Smith data are absent. Existing external
  arithmetic certificates are not silently imported.
- The true ordinary class number and unit saturation are absent.
- `hrows`, `hpi`, and hence the requested integer-kernel connector are absent.
- No red proof-flow or ledger node has been recoloured.
