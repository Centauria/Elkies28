# Batch 09 — KernelFixes compatibility repair

## Accepted scope

Accepted direction: `smxes0ewr`, member `m1`, direction `d2` (KernelFixes).
This is a bounded migration/compatibility result, not proof of full migration,
`rank_elkies28`, ordinary generation, or any remaining Characters declaration.

The `Characters` direction remains open and is not included here. No GRH/RH
assumption, external theorem, project axiom, `sorry`, `admit`, `native_decide`,
`opaque`, `unsafe`, or `implemented_by` is introduced.

Input source SHA-256:
`6ab99304631cea842a551c5c5f0772b72de78a0d4f18049529d3f07952556e67`.

Adopted source SHA-256:
`4379f57b07b1eeb71c52d43220ac2c4cf289ad25c584278ee1f2d6ca93f57a95`.

Exact patch SHA-256:
`1c021ea20d8971800a48eefbd3a24619ed8fb1c19883bab335f1f21ab51789ff`.

An explicit patch roundtrip reproduced the candidate byte-for-byte.

## Actual repair

Only `proof/Lib/DiscreteSeries/Rigidity/KernelFixes.lean` changes.
The two public theorem statements are not changed.

1. On `exists_isUnitaryCasimirGe_generatedModule` and
   `coeff_eq_dsCoeff_of_isKHighest`, the local instance priority of the four
   normed additive/module projections is set to 1001. This resolves the
   `Submodule.addCommGroup`/`Submodule.module` versus normed-space instance
   selection mismatch in the generated submodule.
2. The kernel proof adds `sum_inner` to the existing simplification.
3. A redundant `change` is removed; the existing `refine` already supplies the
   intended public goal, while that change reintroduced the carrier mismatch.
4. `x` is unfolded for the generator simplification.

The first trial with only additive priorities failed. The additional proof
changes above were not replacements by conditional wrappers and did not add a
new module parameter or assumption. Earlier failed candidate/replay attempts
are explicitly not counted as passing checks.

## Coordinator replay, not member-cache acceptance

Copied sources were validated in
`.scratch/elkies28-smxes0ewr-m1-review/member`, not in the member's directory.
The script created a complete root-artifact mirror with **92,253 files and no
missing entries**, then elaborated the patched source and actual consumers to
new private outputs. It did not import member `.olean` files or reuse its
claimed output hash receipts.

The actual coordinator job `jmxetr4yp` returned **RC 0** in approximately 58
seconds, including mirror/setup work:

| Fresh source elaboration | Time | RC |
|---|---:|---:|
| `SquareIntegrability` | 13.43 s | 0 |
| `KernelFixes` | 8.98 s | 0 |
| direct consumer `Grading` | 10.12 s | 0 |
| expanded signatures/axioms | 2.33 s | 0 |

`Grading` is the only current direct importer found by root source search.
The raw return codes `REPLAY_RC=0`, `COORDINATOR_REPLAY_RC=0`, log and artifact
hashes are retained. These timings are fresh elaborations with cached root
dependencies, not a rebuild of the whole repository.

## Actual current-root Lake verification

After adoption, the same hash-matched source was built with Lean 4.36.0 by the
root Lake project. The resulting receipt is
`ARITHMETIC_BATCH09-ROOT-VALIDATION.json`.

```text
ROOT_TARGETS_RC=0
Build completed successfully (18401 jobs)
KERNEL_AUDIT_LEAN_RC=0
KERNEL_AUDIT_PARSER_RC=0
KERNEL_ROOT_VALIDATION_RC=0
```

Actual root timings:

- `Lib.DiscreteSeries.Rigidity.KernelFixes`: **9.3 s**;
- direct consumer `Lib.Weil.Periods.Grading`: **10 s**.

The lock was acquired at **2026-12-08T15:03:47Z**. The Lake job count includes
cached dependencies and is not a theorem count. No full post-patch aggregate
return code is claimed by this component-level receipt.

## Expanded signatures and axioms

Four expanded-signature checks cover
`exists_isUnitaryCasimirGe_generatedModule`,
`coeff_eq_dsCoeff_of_isKHighest`,
`IsUnitaryCasimirGe.exists_prodL2`, and
`integratedRep_fix_of_isKHighest`.

Five axiom reports include those plus the downstream
`isIdempotentKernel_dsCoeffInFrame`. All contain only:

```text
propext, Classical.choice, Quot.sound
```

The parser required exactly five reports, with no missing/unexpected names and
no elaboration errors. Universe suffixes on already permitted foundational
axioms are normalized, not silently accepted as different names.

## Remaining work

The post-Batch08 arithmetic aggregate had additionally failed KernelFixes and
Characters. This batch closes only the KernelFixes compatibility defect. The
Characters direction still has six reported error lines (including heartbeat
limits and the dependent unknown `jump_twist`) and has not been accepted.

Full migration, the next complete arithmetic aggregate, the other 133,640
non-scalar rows, ordinary generation/saturation, exact integral kernel,
class-number comparison, and rank 28 itself remain **NOT YET**. The unrelated
existing scalar log modification is not staged.
