# K28 modular unit-step component

## Scope and tape convention

`proof/K28ModularUnitStep.lean` is a generic finite row-addition tape component.
It does not import the literal selected matrix and does not prove a selected
minor, the selected-to-core sign formula, or the actual global index.

Source inspection established the following conventions:

- `SparseUnitReduce.cpp:247-282` performs `R_i <- R_i - factor * R_p`; the
  `+ i p factor` operation therefore corresponds to `RowAdd` coefficient
  `-factor`. `pivot` calls this with target row `i` and pivot/source row `p`.
- `SparseUnitReduce.cpp:284-310` performs no physical row permutation and no
  row scaling. Consequently this component has no swap or scaling constructor.
- `ExactMinor/unit_bridge.cpp:46-54` keeps original row labels and accumulates
  `pivot_sign` from each pivot value `x` and `cofactor_sign` from `(rr + cc) mod 2`.
  Lines 77-93 combine those signs for the separate row/column-deletion layer.
  That layer is documented but not proved by this finite-tape component.

## Proved declarations

Namespace: `Elkies28.K28ModularUnitStep`.

- `RowAdd.det_apply`: one valid row addition preserves `Matrix.det` over any
  commutative ring (hence over any field).
- `RowAdd.det_run`: chronological replay of any finite valid tape preserves
  `Matrix.det`.
- `sparseUnitReduceStep_eq_updateRow`: the engine-oriented wrapper is exactly
  `A.updateRow dst (A dst - factor • A src)`.
- `det_sparseUnitReduceStep`: the engine-oriented step preserves determinant.
- `Examples.run_tape2`, `Examples.det_tape2`: a two-step `ZMod 5` replay gives
  `!![2, 0; 1, 4]` and determinant `3`.
- `Examples.run_tape3`, `Examples.det_tape3`: a two-step `ZMod 7` replay gives
  `!![1, 4, 6; 0, 1, 3; 1, 3, 2]` and determinant `6`.

The replay matrices use `decide +kernel`. Determinant examples use the generic
invariance theorem, the explicit small determinant formulas and `norm_num`, and
finish the modular arithmetic with `decide +kernel`.

## Verification log

Working directory: `D:\Spaces\Lean\Elkies28`, branch
`local/k28-odd-primary-index`. No build files or dependency versions changed;
no `git add` or commit was performed.

Both runs executed exactly:

```text
lake env lean -j1 proof/K28ModularUnitStep.lean
```

with stdout and stderr redirected separately into `.scratch` as `.stdout.log`
and `.stderr.log` files (the timing receipts are `.meta.log`).

| Log prefix | Start (+08:00) | End (+08:00) | Elapsed | Return code |
|---|---|---|---|---:|
| `.scratch/compile-01` | 2026-12-14T10:17:01.3273958 | 2026-12-14T10:17:08.6119271 | 7.285 s | 1 |
| `.scratch/compile-02` | 2026-12-14T10:17:59.5788981 | 2026-12-14T10:18:05.9768569 | 6.398 s | 0 |

The first run exposed two unfinished `ZMod` arithmetic goals (`-2 = 3` and
`13 = 6`) and one unused-section-variable warning. The final run fixed these;
stderr is empty and all eight checked theorems pass `assert_axioms_only` with
subsets of `{propext, Classical.choice, Quot.sound}`.

Cache boundary: these were direct single-file Lean invocations using the
repository's existing dependency `.olean` cache. No clean build, dependency
rebuild, `lake build`, full-matrix elaboration, BNF/FLINT job, or new `.olean`
output for this module was requested. Thus the successful run validates this
source against the current cached dependencies, not a from-scratch build of
Mathlib or integration into a Lake target. No actual selected-matrix data was
loaded by this module.
