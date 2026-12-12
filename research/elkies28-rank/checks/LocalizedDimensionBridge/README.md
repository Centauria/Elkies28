# Localized dimension bridge

These checks concern the literal surjection
`ClassGroup (smallPlaces.integer FactorField) / 2 → ClassGroup (fullPlaces.integer FactorField) / 2`
and its `ZMod 2` linearization in `proof/K28LocalizedDimensionBridge.lean`.

The dimension proof uses `LinearMap.range_eq_top.mpr` and
`LinearMap.finrank_range_add_finrank_ker`, then rewrites the actual kernel to
`largeRamifiedW` and uses `Elkies28.K28Final.dimW_eq_two`. A submodule equality
`ker = span` alone is never used as a source/target dimension identity.

Run from the workspace root once the local build cache is available:

```powershell
lake env lean -j1 proof/K28LocalizedDimensionBridge.lean
lake env lean -j1 proof/K28LocalizedDimensionAudit.lean
lake -j1 build K28LocalizedDimensionBridge
lake -j1 build K28LocalizedDimensionAudit
```

The checked Lean CLI accepts `-j1` after `lean`. The installed Lake 5.0.0
rejects the requested global `-j1` build spelling (`unknown short option '-j'`).

`K28LocalizedDimensionAudit` imports `K28Audit.AxiomCheck` and requires every
exported bridge theorem and the actual induced map to use only `propext`,
`Classical.choice`, and `Quot.sound`.

The lead owns the Lake manifest integration and has added both new module
names to its `globs` list. See `Verification.md` for dimension orientation,
commands, return codes, and audit-environment notes.
