# Actual factor/norm/S-unit bridge and the localized-class repair

**Status: independently reviewed and repaired unreported artifacts from
`smx441els/m1`.  The actual conditional `dimNormSel ≤ 16 + g_S` interface is
now compiled.  Its two numerical unit/norm facts, class generation,
`g_S≤12`, and `rank_elkies28` are still not proved.**

## A necessary warning about the donor log

The unreported member's `FactorUnitDimension.log` is **not clean**.  A failed
rewrite in `finrank_factorNormRestricted_le_localized` produced `sorryAx` on it
and on `dimFactorNormSel_le_unit_add_localized_class`.  The board's broad
"all axioms standard" claim therefore cannot be used to accept that file.

The culprit is that the generic `NormUnitClass.natCard_normRestricted_le`
produces a proposition about its own `NormUnitClass.NormRestricted` alias,
whereas the subsequent cardinal/vector calculations use
`FactorNormRestrictedSelmer`.  These are definitionally the intended matching
objects but the name-bearing rewrite did not recognize the occurrence.

The repaired file adds only the explicit conversion

```lean
change Nat.card (FactorNormRestrictedSelmer W S p) ≤
  Nat.card (FactorUnitNormKernel W S p) *
    2 ^ classTorsionRank2 (T.integer L) at hcard
```

before the cardinal power-of-two calculation.  With this ordinary unfolding
step, the entire module and all downstream imports compile without `sorryAx`
or any new hypothesis.  No broken theorem has been hidden as an axiom.  The
other five donor modules are unchanged.

## What the compiled bridge actually identifies

* `FactorNormBridge.lean` proves norm commutation with the unique-factor
  projection, preserves norm-square and closed-group membership in both
  directions, and constructs `normRestrictedFactorEquiv` on the actual
  subgroups, not just abstract spaces.
* `FactorNormDimension.lean` promotes this to a ZMod2-linear equivalence and
  proves `dimNormSel = dimFactorNormSel`, and hence the original point-rank
  bound in the one-factor object.
* `NormUnitClassExact.lean` proves exact injections and surjections between
  the restricted class-map kernel and the norm kernel on S-unit square
  classes, then gives a cardinality bound retaining the localized integer
  class group.  `unitNormToRestrictedKernel` is genuinely bijective.
* `FactorUnitClassBound.lean` also supplies an ordinary integral-closure
  weakening.  This does not silently substitute it for the localized group.
* Repaired `FactorUnitDimension.lean` gives both F2 forms, correctly
  distinguishes ordinary B from `(FactorPrimesAbove...).integer`, and proves
  the actual point-rank-to-unit-plus-class interface.  Its localized
  declaration is now clean as well.
* `NormUnitRank.lean` proves the exact finite F2 dimension/range/kernel formula
  on S-unit square classes, and a first conditional 16-plus-integral-closure-
  class estimate.
* The coordinator-added `NormUnitLocalized.lean` gives the actually desired
  localized form: from `hU : dimE28UnitSquare = 29` and
  `him : 13 ≤ dimUnitNormRange`, prove
  `dimNormSel ≤ 16 + classTorsionRank2 (T.integer (AdjoinRoot e28Factor))`.

The factor T is `FactorPrimesAbove` of the real `e28Normal.badPrimes` on the
normalized cubic's integral closure.  This is not an arbitrary renamed closed
model: the constructed norm factor projection comes from the actual Elkies
polynomial and retains its membership predicate.

Twenty-one main axiom reports across these seven modules are all contained in
`{propext, Classical.choice, Quot.sound}`; no `sorryAx`, added axiom,
`native_decide`, or opaque shortcut occurs.  All dependencies were rebuilt in
order in `.scratch/norm-factor-review`, with output oleans in the shared
`.scratch/descent-export`.

## Still explicit numerical and arithmetic gaps

1. `hU=29`: the actual S-unit square-class dimension is not computed here.
   The prospective 26-place count, unit rank 2, and one sign-torsion dimension
   remain to be connected with the literal normalized bad-prime/factor set.
2. `him≥13`: actual norm-range independence is not supplied.  The odd-degree
   scalar norm theorem gives the mathematical lead, but the selected factor,
   its base set, and the 12 bad rational primes still need precise integration.
3. The ordinary K28 integral closure from the relation/class matrix and the
   exact localized factor alias must still be aligned and its input labels
   transported.  Maximal polynomial models alone are not a complete class
   certificate.
4. No gS≤12 is proved.  The remaining numerical argument is either that
   localized-class bound plus this cleaned unit interface, or a true local
   candidate rank check completing ledger #156.

Accordingly, this is a stronger actual bridge than the previous conditional
narrative, but not a numerical Selmer upper bound or final `rank_elkies28`.
Acceptance is based on the independent rebuild, the explicit defect found,
and the repaired axiom checks, not on the abandoned member's board summary.
