# Coordinator verification record

`smx5q390f/m2`, direction d8, was accepted as a local ramified/special-inertia
matrix-propagation component. It is not a Carayol/local-Langlands existence
proof or an `AuxiliaryHilbertPoint`.

## Independent replay

Background job `jmx5qub7u`, exit status **0 after 8 m 28 s**, including the
shared-lock wait:

```sh
bash .scratch/dk-sw-smx5q390f-m2-review/replay.sh
```

The replay rebuilt the accepted R29 and R36 sources, the new
`RamifiedLocalFiltration.lean`, and `Inspect.lean` containing expanded
signatures. It checked the fixed Lean 4.36.0, Mathlib `fc4f59e5`, and
DedekindZeta `15f9d0d3` pins, used `-R` for each source root, and produced
nonempty output oleans. All ten axiom reports are restricted to `propext`,
`Classical.choice` and `Quot.sound`. New sources have no `sorry`, `admit`,
custom axiom, `opaque`, `unsafe` or `native_decide`.

The complete compiler and signature output is retained in `build/replay.log`;
the job's terminal receipt and hashes are in `Independent.replay.log`.
Toolchain/library paths are in `build/`, and `sources.sha256` verifies new and
accepted dependency sources. The R29/R36 copies are byte-identical to the
accepted checkpoint sources.

## Proof and scope review

The new `hinertia` explicitly quantifies over every inertia element, so
multiplicativity gives the lower-triangular property for each Frobenius-power
times inertia element. The actual local-Galois dense family then yields it
throughout the decomposition group. The diagonal characters are continuous,
the upper-left is unramified by its specified inertia value, and nontrivial
ramification is allowed in the other entries. The ordinary basis swap
preserves the `(1,0)=0` and diagonal-value conclusions at every arithmetic
Frobenius.

The Steinberg refinement does not discard the off-diagonal inertia. It turns
matrix multiplication into the exact formula
`β(gh) = β(g) η(h) + ξ(g) β(h)` and its additive restriction on inertia.
The common local basis remains an input, just as the report limits. Nothing
here proves local Langlands, global Hida interpolation, Fitting membership,
full-dual input, or a general DKSW unit.
