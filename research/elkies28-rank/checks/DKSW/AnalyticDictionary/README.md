# Analytic and complete-split target checks

## Completed checks

The retained pinned source tree was built specifically for

```
New.LiteratureInputs.DyadicSplitStabilizer
New.LiteratureInputs.BrumerStarkTheta
New.LiteratureInputs.DyadicUnitAdapter
```

with Lean 4.36.0 and the locked Lake environment. The build completed
successfully (30,897 jobs including cached/replayed dependencies).
`TargetBuild.log` is a concise receipt with the exact result lines and exit
status. The unmodified compiler output and its hash are retained in
`.scratch/dk-sw-literature-build/TargetBuild.full.log` and
`TargetBuild.full.sha256`; the receipt summary is not represented as an
unaltered compiler log. `TargetObjects.sha256` records the three actual
`.olean` files.

After adding the required target import, `Audit.lean` compiled successfully.
Its `Audit.log` contains eleven axiom reports for:

* both `dyadic_theta_all_*_readings` functions;
* `oddLayerValue_ne_zero` and quotient restriction/label identities;
* fixed-field subgroup, complete-split stabilizer, and below-place lemmas;
* original-orbit coefficient extraction;
* `dkClassWord_values` and `dkThetaSharp_eq_classWord_awayTwo`.

Every list contains only `propext`, `Classical.choice`, and `Quot.sound`.
The former audit failure was an unknown stabilizer declaration caused by its
missing import; it was not repaired by weakening or deleting a theorem.

## Boundary

These results verify source objects needed by the eventual literal assembly.
They do not construct DKSW's unit or its global annihilation input, and they
do not discharge `DKSWDyadicUnits` by importing the adapter that consumes it.
A separate paired rebuild and axiom print is the evidence here; no novelty or
independent source-paper proof is inferred from a clean axiom list.
