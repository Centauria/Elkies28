# Actual dyadic-square integral Ribet index (continuation of old m7)

## Outcome

This is a continuation of the stopped `smx5td7ba/m7` direction, not a claim that
its original process was resumed. The retained sources were copied into this
workspace; the old workspace was only read.

The new compiled module `sources/DyadicActualIndex.lean` proves two declarations:

* `extend_project_eq_of_decomp` identifies the supported-character projection
  after transporting old m7's signed minus ring through its full-roster
  equivalence;
* **`ofSquare` constructs an actual `IntegralRibetIndex base 2 M.matrix M.theta`.**

The latter is the targeted actual-index ingredient. It is not `ConeArithmetic`
under another name. Its class-number comparison is obtained from
`dyadic_ribetIndexComparison_of_layer_cone_of_classCoeff` on the literal
`localGlobalSquare` with `cmFixedResidualCoefficient`, genuine local compatible
classes, and the actual induced kernels. `kernelMatrixCokernelEquiv` and
`projectedBasis` supply the matrix presentation. The proof then joins this
arithmetic comparison, determinant transport, supported-roster ideal
contraction, and explicit tame Hecke tests using `IntegralRibetIndex.components`.

No `D.ConeArithmetic M` argument occurs. The full dyadic decomposition condition
enters through old m7's checked `supportedOrderEquiv_of_decomp`, not through a
new assertion that nonzero characters alone imply a Fitting statement.

## Honest input boundary

`ofSquare` visibly retains all of the following as inputs; none is manufactured
by this package:

* the `LayerRibetDatum`, its presentation `M`, and the orientation identity
  `hθ : M.theta = groupRingInvolution ... D.thetaSharp`;
* `hS2`, conjugation into every relevant full dyadic decomposition group;
* the global/local cocycles `z`, `r`, their compatibility `hr`, and surjectivity
  `hv` of the actual square's vertical map;
* genuine residual-kernel bases `V`, `W` and the exact transposed matrix identity
  `hmatrix`;
* a ray level and embedding, the theta readings, and `D.heckeAt M Lvl ι` for the
  ordinary/Hecke comparisons.

The datum's relative, Frobenius, sign, large-prime, zero-value and smoothing
fields remain inputs as well. This does not construct ordinary Hida–Wiles
representations from Hilbert modular forms or prove the cofinal cusp
congruences.

The result is an **integral index object**, not a later determinant-ideal
corollary. Exploratory retained applications requesting `D.tameCusps` and a
classical attachment were not accepted here: reduction of the large index
constructor to its `CuspCongruence` field timed out, so those uncompiled
application declarations were removed rather than reported with `sorryAx`.
Consequently this package does not itself reprove the determinant ideal
equality, R44/R49's Selmer-polynomial membership, or a covariant base-changed
Fitting member. Supplying `ofSquare` is the compiled boundary; it does not
silently discharge those downstream obligations.

It also produces no normalized covariant member, selected-prime unit, full-dual
or full Strong Brumer–Stark statement, general DKSW theorem, ERH result, or rank
result. Supported nonzero characters and determinant identities are not being
used as substitutes for any such conclusion.

## What was wrong with the retained verification state

The retained `DyadicActualIndex.log` was empty and its source had not been
verified. A clean local build at the original 4,000,000-heartbeat limit timed
out in `ofSquare`; Lean then replaced that failed declaration and emitted
`sorryAx` in downstream reports. Its two application declarations also captured
a second `D/M/z/r/hr` context, separating their square data from their matrix
data. None of those invalid application reports is used here.

With `maxHeartbeats = 20,000,000`, the actual-index core elaborates and uses only
`propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, custom
axiom, `opaque`, `unsafe`, or `native_decide` is present. No retained `.olean`
is accepted by the replay.

## Files and replay

* `sources/DyadicActualIndex.lean`: the actual-index proof and its axiom reports.
* `sources/DyadicSupportedCone.lean`: old m7's previously compiled prerequisite, rebuilt.
* `sources/ClassicalAuxiliaryPoint.lean` and
  `sources/ClassicalAuxiliaryInput.lean`: byte-identical R44 prerequisites,
  rebuilt rather than re-accepted from cache.
* `sources/Signature.lean`: expanded signatures and repeated axiom checks.
* `replay.sh`: frozen-environment clean replay and automated source/log audits.
* `logs/replay.log`, `logs/replay/Signature.log`, `logs/compile-times.log`, and
  `logs/sources.sha256`: consolidated and expanded verification artifacts.

Run `bash replay.sh` from this directory. It pins Lean 4.36.0 (commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e5`, DedekindZeta
`15f9d0d3`, and the retained `.scratch/dk-sw-layer-36/source` environment. The
actual-index declaration has an intentionally enlarged elaboration budget and
is the expensive part of replay; this is an elaboration cost, not an additional
mathematical premise.
