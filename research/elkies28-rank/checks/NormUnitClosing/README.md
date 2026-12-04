# Conditional closing adapter after the actual norm/unit/class bridge

**Status: independently rebuilt and accepted scoped component.  The original
unconditional rank target and all three numerical inputs remain open.**

`formal/NormUnitClosingAdapter.lean` supplies the transparent type-level name
for the exact localized rank

`e28LocalizedClassRank = classTorsionRank2 (T.integer (AdjoinRoot e28Factor))`,

where `T = FactorPrimesAbove e28Normal.badPrimes e28Factor`.  Its theorems use
the previously repaired `NormUnitLocalized` module.

There are exactly three remaining data inputs:

* `hU : dimE28UnitSquare = 29`;
* `him : 13 ≤ dimUnitNormRange (factorNormMap ...) (T)`;
* `hg : e28LocalizedClassRank ≤ 12`.

Then:

1. `dimNormSel ≤ 28` and, using the already established lower bound,
   `dimNormSel = 28`;
2. the original pinned curve satisfies
   `Module.finrank ℤ elkies28.Point = 28`;
3. hg is sharp under hU,him: those unit data independently imply `12≤g_S`, so
   assuming `hg≤12` forces `g_S=12`.  Nothing here proves either bound
   without these premises.

The first six declarations culminate in
`rank_elkies28_eq_28_of_localized_data`.  The seventh,
`rank_elkies28_eq_28_of_explicit_localized_data`, repeats hg with its literally
expanded `FactorPrimesAbove ... .integer` type, so an imported print plainly
shows that no ordinary integral closure `B` is being substituted for `T.integer`
and no canonical-Selmer identification has been introduced.

The completely explicit consumer was imported from its own olean after the
adapter: `Consumer.log` displays the expected target implication ending in
`Module.finrank ℤ elkies28.Point = 28`.  All seven main and two consumer
axiom reports contain only `propext`, `Classical.choice`, `Quot.sound`.
Independent timings are adapter 2.60 s and consumer 2.16 s.  Receipts,
original scope notes and SHA256SUMS are retained here.  The only warning in the
original manifest check is one intentionally prefixed Lean-version text line,
not a failed file hash.

No `OMA.solution`, hU, him, hg, 26-place count, base-set count, generation,
GRH or improved matrix certificate has been manufactured.  These data and the
actual ordinary-K28/factor transport remain the substantive open work.
