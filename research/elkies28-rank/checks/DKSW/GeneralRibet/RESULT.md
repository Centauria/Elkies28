# Direction 1: general Ribet/Fitting progress

## Verified results

This is a **new bounded arithmetic/Fitting component, not a proof of
`ERHLiteratureInputs.DKSWDyadicUnits`**.  Eight declarations in
`CuspidalIrreducibility.lean` and `GeneralSelmerRibet.lean` compile with the
required Lean 4.36.0 toolchain and use only `propext`, `Classical.choice` and
`Quot.sound`.

1. `HilbertPointSystem.ordinary_of_localized_cusp` produces the complete
   ordinary attachment at the distinguished localized cusp point.  The proof
   calls the existing, already compiled
   `ordinary_representation_of_localized_cuspidal_point`: its strict spherical
   Hecke trace estimate on the actual nonzero cusp form excludes a stable line.
   The auxiliary ordinary flags supply the inertial roots through Frobenius
   interpolation.

2. `stabilizedIrreducibilityInput_of_localized_cusp` proves, for **every**
   `G : StabilizedGlobalInput F p`,
   `StabilizedIrreducibilityInput F p G` with no additional argument.  Thus the
   separate irreducibility package listed as an unresolved input in R16 was not
   an independent mathematical obligation.  Independently, m4/d3 found and
   compiled the same core observation; the coordinator can choose either core
   proof.

3. `LocalizedAttachmentInput.of_global_of_localized_cusp` and the new
   `OrdinaryRibetTest`, `CofinalRibetTest`, and `IntegralRibetIndex` consumers
   remove `irr` through the determinant and ideal-equality chain.  In
   particular, `IntegralRibetIndex.ideal_eq_of_global_of_localized_cusp` takes
   only the test, its cofinal cusp congruence, `G`, and auxiliary ordinary flags.

4. `LayerRibetDatum.polynomial_mem_fitt_of_global_of_localized_cusp` is the new
   endpoint on the real layer.  Given a presentation `M`, `A : D.ConeArithmetic M`,
   the associated cofinal cusp congruence, `G`, and `ord`, it returns literally
   ```lean
   D.polynomial ∈ New.Selmer.fitt ℤ_[p][X] D.selmer ⊔
     Ideal.span {(X ^ D.order - 1 : ℤ_[p][X])}
   ```
   for arbitrary prime parameter `p`, including `p = 2`.  This composes the
   previously unused `RibetLayerPresentation.mem_fitt` with the integral Ribet
   equality.  There is no odd-prime implication guard, no `sorry`, no analytic
   proxy for the module, and no renamed target proposition.

## Why this changes the residual gap

The earlier R16 list counted three separate global provisions:
`StabilizedGlobalInput`, `StabilizedOrdinaryInput`, and
`StabilizedIrreducibilityInput`.  The last is now proved from the first and the
actual localized cusp specialization; auxiliary ordinary flags are the only
local representation data additionally consumed.  The no-`irr` chain now reaches
an actual unguarded Selmer Fitting member, rather than stopping at an abstract
one-point attachment.

## Exact remaining gaps; no overclaim

No constructor for `G : StabilizedGlobalInput F p` or for its auxiliary ordinary
provision `ord` was found or proved.  The cofinal ordinary cuspidal congruence
and the `ConeArithmetic` data (Hecke comparison, real arithmetic square/H5 and
Euler readings) also remain real inputs.  The new Selmer module `D.selmer` is
not silently identified with the fully marked Ritter–Weiss cone:
`KernelWordDivisibility`/fully marked `inverseClassTheta`, the full-dual
Strong Brumer–Stark member, and normalized ideal/unit production all remain.
Consequently this submission does not prove DKSW Theorem 1.2, Theorem 1.1,
`DKSWDyadicUnits`, or the classical `n = 1` case.

## Files and verification

* `CuspidalIrreducibility.lean`: seven declarations and seven axiom reports.
* `GeneralSelmerRibet.lean`: the actual layer Fitting declaration and report.
* `CuspidalIrreducibility.replay.log`,
  `GeneralSelmerRibet.replay.log`: final clean pinned builds.
* `Verification.txt`: toolchain, cache revisions, source/object hashes and
  terminal replay receipt.
* `replay.sh`: rebuilds both modules in this directory, using the shared
  compile lock and pinned Lake `LEAN_PATH`.
* `source-hashes.sha256`: hashes of new sources and the relevant retained
  sources.

No git commit, toolchain change, Lake update, cache rebuild, public action, or
write outside this member directory was performed.
