# Coordinator verification: actual dyadic-square integral Ribet index

## Accepted scope and process

`smx61qqk0/m1` is accepted for **constructing the actual `ofSquare` index
object**, not for producing ordinary Hida–Wiles families, cusp congruences, a
determinant/Fitting equality, or the full Brumer–Stark theorem. This is the
continuation of old m7, not the literal resumption of its old process.

The coordinator froze the source and ran the complete frozen replay under the
shared compile lock:

```sh
bash .scratch/dk-sw-smx61qqk0-m1-review/replay.sh \
  > .scratch/dk-sw-smx61qqk0-m1-review/coordinator.stdout.log 2>&1
```

It exited `0` in **860,577 ms**. The expensive `DyadicActualIndex` segment
itself ran from 14:02:56 to 14:15:04, and `Signature` completed at 14:15:25.
The five implementation/signature rebuilds produce **15 axiom reports**, each
using only `propext`, `Classical.choice`, and `Quot.sound`. The enlarged
elaboration heartbeat is recorded, not described as a speedup or a change of
mathematical statement. There are no `sorry`, `admit`, custom axioms,
`native_decide`, `opaque`, or `unsafe` declarations in the accepted sources.

The two R44 sources were byte-compared to the accepted
`CovariantSelmerFitting` copies; `DyadicSupportedCone` matches old m7's file.
The earlier `DyadicActualIndexApplications` elaboration failure is not bundled:
its `sorryAx`-producing consumer declarations have been removed, rather than
being edited into an unsupported theorem. This acceptance does **not** claim
`cusp_ofSquare`, a determinant equality, or R44/R49's Fitting conclusion.

## Mathematical audit

`ofSquare` constructs `IntegralRibetIndex base 2 M.matrix M.theta` on the
literal `localGlobalSquare` with actual local compatible classes. It uses:

* `dyadic_ribetIndexComparison_of_layer_cone_of_classCoeff` for the genuine
  arithmetic length comparison;
* `kernelMatrixCokernelEquiv` with the surjectivity of the vertical map and
  the residual-kernel bases for actual Nabla presentation;
* `projectedBasis`, the transposed determinant formula and ring-equivariant
  minus/cyclic coefficient specialization;
* the dyadic-decomposition-supported character equivalence and genuine ideal
  contraction, followed by `IntegralRibetIndex.components` and tame Hecke tests.

The source retains `hθ`, the full dyadic decomposition `hS2`, `z/r/hr`, the
surjection, bases/matrix identity, ray level, theta readings and Hecke data.
No ordinary representation, cusp congruence, cofinal family, normalized lift,
full-dual input, selected-prime unit, ERH or rank conclusion is manufactured.
Character nonvanishing by itself is not used as a Fitting inclusion.

Receipts: `logs/replay/`, `logs/compile-times.log`, `logs/sources.sha256`, and
`coordinator.stdout.log`. Adopted source files were byte-compared with the
independent reviewer copies.
