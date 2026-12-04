# Direction A: actual S-unit square-class dimension

## Result and boundary

This is a compiled arithmetic/interface component, **not an unconditional
`Module.finrank ℤ elkies28.Point = 28` proof and not a new `OMA.solution`**.

Let `B` be the literal normalized-factor integral closure
`e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor`, and let `T` be the literal
`FactorPrimesAbove e28Normal (e28Normal.badPrimes (𝓞 ℚ)) e28Factor`.
The final module proves, with no numerical premises, that the ordinary integral
unit rank of this actual `B` is two, and proves the equivalence-labelled
reduction

```
T.ncard = 26 ↔ dimE28UnitSquare = 29
```

(supplied by `actual_ncard_eq_26_iff_dimE28UnitSquare_eq_29`, with the forward
arithmetic implication also available separately).  The 26-place calculation remains
unproved.  It is not inferred from twelve bad rational primes, from PARI output,
or from ordinary K28 class data.

## Proved components

* `UnitSquareRank.lean`
  * `natCard_sUnit_torsion_two_eq`: in characteristic zero the S-unit
    2-torsion is exactly `{1,-1}`, hence has cardinal two.
  * `finrank_unitSquareClasses_eq`: the F2 dimension of S-unit square classes
    is `finrank ℤ (Additive (S.unit F)) + 1`.
  * `finrank_unitSquareClasses_eq_rank_add_ncard`: after the standard S-unit
    rank theorem, this is `finrank ℤ (Additive Bˣ) + S.ncard + 1`.
  * `finrank_unitSquareClasses_numberField`: number-field form
    `Units.rank F + S.ncard + 1`.
  * `dimE28UnitSquare_eq_rank_add_ncard`: the same formula on the literal
    Elkies factor `B,T`, not on a substituted ordinary K28 model.
  * `primesAboveEquivSigma` and `ncard_primesAbove_eq_sum_fibres`: literal
    primesAbove are the disjoint sigma of their `under`-fibres, with an exact
    cardinality sum.
* `UnitRankTransport.lean`
  * `finrank_units_ringEquiv`: ring equivalence induces an additive/integer-
    linear equivalence of unit groups, so preserves integral unit rank.
  * Given a ring equivalence from the actual factor integers to the K28 maximal
    order, the proved totally-real-cubic rank theorem gives unit rank two.
* `PrimeAboveFibres.lean`
  * `underFiberEquivPrimesOver` proves
    `{w // w.under R = v} ≃ v.asIdeal.primesOver B`.
  * `ncard_primesAbove_eq_sum_primesOver` gives the ideal-level sum.  Thus
    distinct-prime/exhaustion certificates can be inserted prime by prime;
    neither kind of certificate nor the total 26 is asserted here.
* `vendor/FactorRingTransport.lean`
  * Frozen copy of C/m1's actual ring transport at the hash recorded in
    `checks/SHA256SUMS` (`1510b311...4dc4a5bd`).  It was independently rebuilt
    in this directory with `--root=vendor`; it is not accepted from a board
    claim.  It supplies `factorIntegersRingEquiv_K28`, whose own axiom list is
    standard.
* `UnitSpaceBridge.lean`
  * `actual_factor_unit_rank_eq_two`: no hypotheses.
  * `dimE28UnitSquare_eq_29_of_actual_ncard`: only the literal 26-cardinal is a
    hypothesis.
  * Equivalent literal `under`-fibre-sum and ideal `primesOver`-sum adapters.
  * `rank_elkies28_eq_28_of_actual_ncard_and_localized_data`: combines the
    resulting `hU` with the existing closing adapter, retaining actual `him`
    and `e28LocalizedClassRank ≤ 12` hypotheses.  No ordinary class group is
    substituted for the localized `(T.integer ...)` group.

## Explicitly open after this module

1. `T.ncard = 26`, equivalently the proved literal fibre/primesOver sum = 26.
   Actual bad-prime enumeration, decomposition and exhaustion are still needed.
   The separate P1/P2 primality certificates do not discharge this.
2. `13 ≤ dimUnitNormRange (factorNormMap ...) T` (`him`).
3. `e28LocalizedClassRank ≤ 12`, on `T.integer (AdjoinRoot e28Factor)`.
4. Consequently the original exact main goal is not proved.  The final
   original-goal-shaped theorem is conditional on all three inputs above.
   No GRH class generators, `hgen`, `hA`, or `hr` are silently introduced here.

## Reproduction and audit

Run `./build.sh` from this directory.  It compiles five modules serially with
`lean -j 1`, using prebuilt project dependencies in
`.scratch/descent-export` and writing only this member's `.clean-build` and
`checks` directories.  It does not use a large `import Mathlib` build.

Clean rebuild recorded in `checks/exit-status.tsv`:

```
01_UnitSquareRank              0
02_UnitRankTransport           0
03_PrimeAboveFibres            0
04_VendorFactorRingTransport   0
05_UnitSpaceBridge             0
```

Lean version and timestamps are in `checks/environment.txt`.  Source and olean
hashes are in `checks/SHA256SUMS`.  Every `#print axioms` report is retained in
the five logs and `checks/all-axioms.log`: all theorem outputs are contained in
`{propext, Classical.choice, Quot.sound}` (the pure equivalence definition uses
only `propext, Quot.sound`).  The rebuild script also scans final logs for
`sorryAx`/Lean errors and deliverable sources for `sorry`, `admit`,
`native_decide`, `opaque`, added `axiom`, and `#error`; both scans are clean.
