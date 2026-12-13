# Exact selected-minor scalar and primitive replay

This directory packages the **external exact integer quotient and compact
primitive relation** used alongside the separately produced minor determinant.
It is not a new selected-minor computation or a Lean numerical index theorem.

## Replayed result and dependencies

The compact relation uses the 92,638 checked IDs now also represented in
`K28SelectedRowLiteralData`. Its complete original-row identity is

```
-D * FullData.A[4] + sum_j c_j * FullData.A[selected_j] = 0,
```

with a positive `D` and an integral Bezout certificate of primitivity.
The exact original sparse signed matrix is an explicit input, not cached test
data in this repository. This package reads the larger private primitive text,
checks the identity directly at all 92,638 coordinates, and links its 'D' to
the independent determinant receipt. The relation has 78,261 nonzero selected
coefficients and is about 840 MB; do not commit that generated coefficient
payload.

The independently produced determinant divided by 'D' is exactly `-2^20`.
Together with the earlier strict determinant bound and the established two-primary
lower bound, this supplies the earlier **external** certificate for quotient
index `2^20`, and excludes all odd-primary factors. That certificate does not
establish ordinary `hrows`, `ordinaryPi` surjectivity, or the true class number.
Its numerical determinant and row relation are not yet faithfully replayed by
the Lean kernel.

## One bounded replay command

From the repository root, with the explicit inputs present:

```powershell
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28GlobalIndex/ExactIntegerMinor/replay.py `
  --receipt .scratch/k28-determinant-estimate/switch8-ready-20261212-045320-877/live8/core-determinant.receipt `
  --receipt-sha256 756a2ea017d7414b0221d52d84827cbd1fdd2b5c58a15bc0f309f5ed512fd42e `
  --primitive .scratch/k28-root-index-review/public-source-complete-20261211-183407-358/prepared/primitive.txt `
  --primitive-sha256 ecd6f8d14f82820e2311884c18c60ccb94e94620a05753ca36d3c193da45f3ab `
  --primitive-run row-relation `
  --row-ids research/elkies28-rank/checks/K28GlobalIndex/PrimitiveLeftRelations/input-data/v2minor.ids `
  --row-ids-sha256 455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f `
  --matrix .scratch/k28-odd-primary-index/inputs/source.sparse `
  --matrix-sha256 64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45 `
  --old-modular-receipt .scratch/k28-index-determinant/real-20261211t2103/exact-mod-det.receipt
```

The root independently ran this actual entry point in
`pwsh-33cf45800aaf47a2`, UTC 2026-12-13T03:50:43.1086632Z–03:51:21.3062014Z,
RC 0. Its receipt is `.scratch/k28-scalar-public-root-20261213b.txt`: all 92638
row-relation columns zero, integral Bezout identity, quotient remainder zero
and strict `0<1048576<2097152` bound. No peak-memory instrumentation is claimed
by this standard-library command. It uses only the checked external exact
integer inputs and standard Python 3.12. It deliberately labels
`FRESH_INTEGER_DETERMINANT_RECOMPUTED_HERE 0` and
`FLINT_EXTERNAL_SOFTWARE not_Lean_kernel_certificate=1`.

An invocation accidentally attaching the old `ScalarReplay` flags to this newer
entry point returned RC2; it was not a replay failure of the source arithmetic
and is not counted as successful. `ArithmeticReplay.md` describes both the
native scalar implementation and the original production commands. The
`--old-modular-receipt` option in those notes follows the actual CLI.

For an explicitly differently labelled, potentially expensive fresh exact
FLINT determinant use `replay.py --compute-core-determinant` with a genuinely
new `--private-run` directory and all native source inputs. Never conflate that
with the receipt verification above. Git tracks the source and fixes its
versions. No native binaries, Python reports, logs, output artifacts, or other
private inputs are committed.

See `ArithmeticResults.md`, `ArithmeticReplay.md`, `WitnessArithmeticTests.py`,
and `NativeApiTest.c` for the independent checks, negative controls, and exact
scope. A bounded coefficient-support kernel is maintained separately at
`K28PrimitiveIntSupport`; it does not complete the above huge relation in Lean.

**NOT YET:** `Nat.card (V/R)=2^20` is not publicly derived in Lean from this
external package. `NumberField.classNumber K28Cubic.K`, a complete ordinary
presentation, and the final only-`hrows/hpi` kernel equality remain open.
