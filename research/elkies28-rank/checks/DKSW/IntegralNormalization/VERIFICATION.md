# Coordinator verification record

`smx5n7aeg/m2`, direction d8, was accepted after source and statement review.
The main parity and normalization sources are byte-identical to its submission;
the `m6deps/` files are byte-identical to the three dependency files recorded
in its `Sources.sha256`.

## Rebuild

The coordinator copied those nine hashed submission/dependency files, including
`RESULT.md` and `replay.sh`, to a separate review directory and ran

```sh
bash .scratch/dk-sw-smx5n7aeg-m2-review/replay.sh
```

The command exited **0 in 62 seconds**. It rebuilt `MinusGroupRingBasis`,
`DyadicIntegralLift`, `ActualLayerIntegralNormalization`, the two new parity /
obstruction files, the main normalization file, and `InspectFinal`. All source
roots were explicit, the compiled review directory preceded the library paths,
and the shared lock was used. The replay script differs from the submitted one
only in computing `ROOT` robustly, reading the frozen `m6deps/` copies, and
changing to its own directory before build and hash output. No proof source was
changed.

The original four new source hashes are preserved in `Sources.sha256`; the
recalculated dependency hashes match the submission's values. Compilation logs
and the expanded main signature are under `build/`. There are **12** standard
axiom reports across the designated new-module and signature logs. A separate
coordinator audit counted all 12 and found only `propext`, `Classical.choice`
and `Quot.sound`. No `sorry`, `admit`, custom axiom, `opaque`, `unsafe`, or
`native_decide` occurs in the seven implementation/check files.

The replay used Lean 4.36.0 and `m6`'s pinned layer-36 library paths; the exact
compiler output is `build/replay-toolchain.log`.

## Scope checked

The parity proof applies the actual `DyadicEvenVanishing.smoothed_conj_eq_neg`,
through the surjective quotient restriction and inverse labels, not an
assumption that smooth coefficients are odd. The integral lift uses the explicit
minus-orbit coordinates, then applies both $(1+c)\Theta=0$ and
$(1+c)\xi=0$ to the retained norm correction, cancelling integer multiplication
by two. The conclusion is the source-shaped integral `layerWord` equation, not
just its quotient by $(1+c)$.

This does not produce the original normalized Fitting member $\delta$, the
independent selected-prime equation (10), full-dual input or a unit. The report
and main theorem correctly retain those boundaries.
