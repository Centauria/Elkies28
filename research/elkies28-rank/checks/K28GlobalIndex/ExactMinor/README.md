# Actual K28 selected minor: source, sign and exact modular data

**Scope.** This is an external arithmetic component for the actual square
`B := FullData.A[selectedRows]`, with `92638` rows/columns. It is not an
ordinary class-number computation and not yet an unconditional Lean
`Nat.card` theorem. The root agent independently reviewed and replayed it.

The data include a primitive left relation `c B = d A[4]`, with
`0 < d`, `gcd(d,c_0,...,c_92637) = 1` and an explicit integral Bézout identity.
The sparse unit replay gives `det(B) = −det(core)` for the checked
`15746`-square core. At the proven prime `1000000007`, the exact modular
component is

```text
det(core) = 280310566  (mod 1000000007)
det(B)    = 719689441  (mod 1000000007)
d         = 749471937  (mod 1000000007)
```

The separate classical-LU permutation/diagonal product agrees with the FLINT
`nmod_mat_det` result. This is exact modular arithmetic, not a floating-point
approximation or an integer-determinant certificate by itself.

## Replay with standard Python 3.12

No Python package, Conda, `uv` invocation or shell launcher is required. Use
native Windows Python and native `clang++`, plus the separately supplied
FLINT 3.6.0 headers, DLL/runtime and import library. The root C++ sources are
included; there is no opaque DLL-only checker in this component.

`source-inputs` supplies four files `v2minor.ids`, `v2minor.pivots`,
`inact64.ops`, `dixon-extra4-full.cert`. The following single invocation
regenerates the current matrix, compares it to the independent source
decoder, selects `B`, replays the unit tape and primitive relation, then
checks the **explicitly named** previously verified native modular receipt:

```text
python -B research/elkies28-rank/checks/K28GlobalIndex/ExactMinor/replay.py ^
  --private-output NEW_PRIVATE_OUTPUT ^
  --source-inputs INPUTS ^
  --verified-receipt exact-mod-det.receipt ^
  --threads 2 --strict-quotient-bound 2097152
```

The output directory must be new and beneath the repository `.scratch/`.
This is a **fresh current-source/core/primitive replay with a named cache for
the large native determinant only**. It does not call that cache a fresh
native modular-determinant calculation or an integer-determinant certificate.
The cache-status line refers only to that large modular calculation; the unit
and primitive source replays above have really executed. Its provenance
fields keep `native_determinant_recomputed_here = false`. The required bound
`2097152 = 2^21` comes from the separately verified directed interval
component in the parent `K28GlobalIndex` replay; it is not recovered from a
modular residue nor from an external class-group assumption.

For a fresh large native run, omit `--verified-receipt` and additionally
provide `--flint-include DIR --flint-library LIB --runtime DIR`. An explicitly
provided `--native-exe` can replace local compilation if it is tested with
the same small fixtures. With source inputs, this still reconstructs the
matrix/core/relation before running the modular determinant producer.

To rebuild the import library for the supplied native FLINT 3.6.0 DLL ABI,
use the included `flint-imports.def` with `lld-link` in a private directory:

```text
lld-link /machine:x64 /def:flint-imports.def /out:NEW_PRIVATE_DIR/flint.lib
```

`flint_mod_det.cpp` is linked with `-rtlib=compiler-rt`; the component's
static ABI assertions restrict this producer to the checked Windows/MSVC
FLINT 3.6.0 layout. `unit_bridge.cpp` includes the actual committed
`../SparseUnitReduce.cpp`, not a private renamed copy.

A smaller native receipt-only continuation can be demonstrated with existing
authenticated `core`, `core.map`, `core.index`, `primitive` and row-ID inputs;
these are explicit data assumptions in the cache boundary, not a hidden
pretence that this invocation proved all upstream matrix facts.

## What the source checks

- Canonical sparse indices, dimensions, row mapping, primitive denomination,
  and the integer Bézout sum. Source-input mode really replays the primitive
  relation over the actual selected matrix, not just its file checksum.
- Exact `±1` pivots, original row/column labels, the elimination cofactor sign
  and the selected/core determinant sign. There are no row swaps hidden in
  the output rows. Modular array offsets remain local retained-order
  indices; original column IDs must not be substituted as dense offsets.
- Exact FLINT residues, rank, algorithm label, version and complete strict
  receipt format. A zero determinant returns an unusable-data status, not a
  spurious index theorem.
- Small synthetic integer controls including signed `±1` pivots, a
  fraction-free Bareiss determinant reference, real FLINT executions of both
  `det` and classical LU, and a zero core returning code 3.

Private receipts record real commands, exit codes and direct-child process
peak memory where available. Logs, timestamps, executable files, JSON
metadata and native outputs remain in the named private output directory and
are not committed to Git.

## Remaining gaps

This component does not by itself prove that `V/R` is finite/equal to
`(Z/2)^20` inside Lean. The already existing algebraic implication needs its
strict minor-bound datum and admissible Lean checking. Existing Lean
statements in `K28ActualOddPrimary` remain conditional until such a numerical
input is supplied. It also proves no actual ordinary class number, ordinary
row relations, surjectivity, or the final kernel connector with only
`hrows/hpi`.
