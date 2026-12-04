# Consolidated norm/factor arrow: only ncard 26 and localized gS remain

**Status: independently compiled coordinator adapter.  It reduces the original
rank theorem to exactly two arithmetic inputs, without providing either.**

The accepted m3 certificate first proves the two large bad primes via 19
recursive Lucas/Pratt nodes, using Mathlib `lucas_primality`, `norm_num` and
`reduce_mod_char` rather than trusting PARI results.  It then proves the literal
base `badPrimes (𝓞 ℚ)` has exactly 12 places using
`Rat.HeightOneSpectrum.primesEquiv`, its `natGenerator`, the
`BadPrimesE28.mem_badPrimes_iff` characterization, and the explicit prime-divisor
list of `2*ΔZ`.  `HimClosed` consequently proves `13≤dimUnitNormRange`
without an hcard premise.

The accepted m5 modules prove characteristic-zero S-unit two-torsion exactly
`{±1}`, the exact S-unit square-class dimension formula and unit rank invariance
under ring isomorphism.  Using the verified ordinary factor-ring equivalence,
the actual unit rank is two.  Hence

`dimE28UnitSquare = 2 + T.ncard + 1`, so
`dimE28UnitSquare = 29 ↔ T.ncard = 26`.

The T fibres are disjoint under `under`; there are also ideal `primesOver`
versions for pointwise decomposition and exhaustion checks.  None of these
sources asserts the 26 sum.

`formal/NormUnitFullAdapter.lean` combines those results.  If

```
hcard : T.ncard = 26,
```

then the ordinary unit-space formula supplies hU, while the already complete
scalar norm injection supplies him.  The consumer with the additional same
localized-class hypothesis

```
hg : classTorsionRank2
   (T.integer (AdjoinRoot e28Factor)) ≤ 12
```

produces the original pinned `Module.finrank ℤ elkies28.Point = 28`.
There is no additional base-cardinality, him, hU, B, canonical-Selmer,
GRH or generation hypothesis in the statement's two data inputs.  In particular,
the ring pairing m1/m5's ordinary ring equivalence is not substituted for
`T.integer`: the remaining hg is explicitly the localized S-integer group.

The combined adapter builds in 2.43 s, with only
`propext/Classical.choice/Quot.sound` on both declarations.  Exact m3/m5 sources,
clean rebuilds, group/rank and prime-fibre audit receipts are kept in
`../BadPrimePlaces/` and `../UnitSpace/`.  A frozen vendor `FactorRingTransport`
used by m5 contains the actual ring equivalence in its first part; its later
primary counterpart extends that part with class/payload instances, without
needing a different unit-space object.  The adapter consumes these typed
constructions, not their file names.

The two remaining inputs are **not proved**.  Full splitting/exhaustion toward
26, the actual localized class-rank bound, GRH generation where required, and
the official `OMA.solution` are still open.  The new run solves scoped
components, not the main goal.
