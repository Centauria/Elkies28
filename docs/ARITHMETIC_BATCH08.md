# Batch 08 — Holomorphic, class-field, projection and mixed-model compatibility

## Scope and baseline

Coordinator baseline: `6abaa16085facc899a882fe117aea31899ab0683`, Lean
`leanprover/lean4:v4.36.0`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

This batch repairs **compatibility of migrated proofs with the current Main
Lake environment**. It does not prove `rank_elkies28`, ordinary generation,
all non-scalar rows, the exact integral kernel, odd-primary saturation, or the
final `g_S = 13` wiring. No GRH/RH premise, project axiom, `sorry`, `admit`,
`native_decide`, `opaque`, `unsafe`, `implemented_by` or external theorem
assumption is introduced. The default target remains `K28Audit.All`.

The six edited source files are:

| Module | Output source SHA-256 |
|---|---|
| `Lib.ClassField.Global.GlobalFundamentalClass` | `8413dcede977681f103b762ab6db4f422ba1c9bf3f7d5a6f536610985aeaba4a` |
| `Lib.ClassField.Global.GlobalClassFormation` | `9aee58c9231db70bd3819628caa5a6660db174fac7d5c59cb884167dcc44887b` |
| `Lib.Shimura.Uniformisation.HolomorphicFamilies` | `bb41ea92bd1b0dd1a91b83dc340578faa2045e49b061915e9db32db3f75a4bb0` |
| `Lib.General.Geometry.GaloisCovers` | `a621f6235d0552fc958fb57393546f09e5f0f60fbb9363d39a234e3631d0235e` |
| `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration` | `b61292852105a9815e3bc109bf95f5038d243ceb3b3f16d30c34f3cb07a517d7` |
| `Lib.Weil.MixedModel.ZeroTerm` | `c9cd8e471750f49dcfeb4fde13328e8427dbb3996c21ae5e26cce1ce68955ecc` |

Canonical provider sources were not modified. Their original paths and input
hashes remain in `ARITHMETIC_PROVIDER-MAP.tsv`; the six changed output hashes
were updated in `ARITHMETIC_PROVIDERS.sha256`.

## Repairs

### HolomorphicFamilies

The signature computation now normalizes commuting matrix/vector coefficients
in the existing simplification. The Riemann-form conclusion is proved using an
explicitly typed `F : RealComplexForm V →+ LinearMap.BilinForm ℝ V`, its
`map_add` and `map_neg` laws, and `sub_eq_zero`. This avoids both the incorrect
generic negation rewrite and an ambient/subtype ambiguity. The public
`Uniformisation.hasSignature_iff` and
`HasThetaCoords.riemannForm_eq_of_isFrame` statements are unchanged.

The earlier two-line `map_neg` proposal was **not** accepted: it failed under
the root default elaboration settings. The adopted typed proof was checked in a
small generic example before recompiling the entire module.

### GlobalFundamentalClass and GlobalClassFormation

The cocycle construction separates `toMul_add` from the equivariant idele-class
inclusion. The additive type is explicit throughout; no incorrect
`Additive.toMul_add` identifier is used. The actual Galois action is preserved
definitionally, with no additional hypothesis.

A declaration-local `maxHeartbeats 4000000` handles the later measured
250000-heartbeat timeout in `isTrivialH1_ideleClassModule`. The original
canonical Lake environment used that bound globally. It is not silently
imposed on other modules.

`GlobalClassFormation` additionally has file-local
`set_option maxSynthPendingDepth 3`, following the already accepted Batch 01
pattern. Without it, root elaboration failed to find the additive idele-class
`ℤ`-module and to type `toIntLinearMap`. No public binder, representation, norm
map, field extension or theorem conclusion changed.

### GaloisCovers

The file also locally restores `set_option maxSynthPendingDepth 3`. Root
elaboration otherwise failed at the two standard scalar-tower uses in
`hN_inj` and `exists_algebraMap_pi_eq`. Other source bytes are unchanged.

### HighestVectorsAndFiltration

The positive compression proof first distributes inner products over
subtraction and scalar multiplication. Symmetry then uses
`U.inner_orthogonalProjectionOnto_eq_of_mem_right` and
`U.inner_orthogonalProjectionOnto_eq_of_mem_left` directly on
`U.orthogonalProjectionOnto`.

The positivity conclusion uses a companion identity specialized to the
membership proof `hy`:

```lean
have h_proj_inner (w : H) : ⟪y, U.starProjection w⟫_ℂ = ⟪y, w⟫_ℂ := by
  rw [← inner_conj_symm, U.inner_starProjection_left_eq_right,
    U.starProjection_eq_self_iff.mpr hy, inner_conj_symm]
```

This replaces the proposed `starProjection_apply` simp argument, which really
looped together with `coe_orthogonalProjectionOnto_apply`. No recursion-limit
increase, new positivity assumption or altered Casimir bound is used.

### ZeroTerm

Only the declaration
`IsAdapted.omega_schrodingerOp_of_isMixedLaw` is preceded by the scoped option
`set_option maxHeartbeats 4000000 in ...`, before its documentation comment.
The current root default had genuinely timed out at the original line 640.
No theorem proof or statement was weakened.

## Independent fresh/private verification

Verification used copied, hash-recorded sources in
`.scratch/elkies28-batch08-review`, a symlinked overlay of the current Main
root artifacts, and new private `.olean` outputs. These are **fresh source
elaborations against cached current Main dependencies**, not a fresh rebuild
of all dependencies and not root-Lake success. Root source and root `.olean`
files were not written by the private replay.

The accepted fresh source builds are:

| Module | Real time | Result |
|---|---:|---:|
| `Lib.Shimura.Uniformisation.HolomorphicFamilies` | 16.46 s | RC 0 |
| `Lib.General.Geometry.GaloisCovers` | 17.70 s | RC 0 |
| `Lib.ClassField.Global.GlobalFundamentalClass` | 20.31 s | RC 0 |
| `Lib.ClassField.Global.GlobalClassFormation` | 95.06 s | RC 0 |
| `K28QuadraticBackward` | 23.98 s | RC 0 |
| `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration` | 33.76 s | RC 0 |
| `Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability` | 32.16 s | RC 0 |
| `Lib.Weil.MixedModel.ZeroTerm` | 32.01 s | RC 0 |
| `Lib.Weil.MixedModel.ThetaInvariance` | 15.38 s | RC 0 |

There are **23 required expanded-signature/axiom reports** for this batch:
2 Holomorphic, 13 class-field, 4 discrete-series and 4 mixed-model reports.
Every report has exactly the permitted foundational axioms (up to Lean's
universe suffixes):

```text
propext, Classical.choice, Quot.sound
```

The parser requires the named reports, rejects missing/unexpected declarations
and errors, and does not accept `sorryAx`, `Lean.ofReduceBool` or externally
declared arithmetic inputs. The frozen source receipt is
`.scratch/elkies28-batch08-review/SOURCE.sha256`.

## Accepted unchanged adelic dependencies (smxeb0f9h/d3, m3)

The genuine current-root aggregate also freshly built six unchanged modules:
`FirstMinimumShortBases`, `PolarDecomposition`, `MinkowskiTheorems`,
`FiniteVolume`, their consumer `DefiniteClassSums`, and `LocalConditions`.
The member explicitly left its own signature/axiom replay unexecuted.

The coordinator separately verified every source/object hash in
`logs/root/root-source-artifact.sha256` and elaborated the root `AdelicAudit`
in **3.31 s, RC 0**. All **23** required expanded signature/axiom reports are
present and standard-only. The m3 result was accepted only in this bounded
scope. `Characters`, the complete aggregate and rank 28 were not accepted or
claimed. No source change from this direction was adopted.

The other two directions ended without reviewable submissions. Their
uncompiled candidates were not counted as accepted solutions.

## Deliberately omitted validation evidence

The first private experiments contained loader/setup and driver errors:
partial private overlays, a nonexistent `-Dmodule-header=false` configuration
option, mismatched audit-log names, and malformed candidate paths. Failed
candidates and logs are preserved separately in
`.scratch/elkies28-batch08-review/failed-proof-v1` and
`logs-failed-v1`; these experiments are not reported as successful replays.

## Completed root validation

The adopted source bytes also passed the **actual current-root Lake build**.
The receipt is `ARITHMETIC_BATCH08-ROOT-VALIDATION.json`, copied from the
completed verifier's machine-written result.

The first queued verifier, `jmxeouwq1`, waited for descriptor-9 lock for one
hour and timed out **without starting Lean**. This is a scheduling timeout, not
a proof failure; its empty return-code file is preserved separately in
`root-validation/queue-timeout-01.json`.

The rescheduled verifier `jmxer50yr` acquired the lock at
**2026-12-08T13:58:47Z**. It returned:

```text
ROOT_TARGETS_RC=0
Build completed successfully (29605 jobs)
HolomorphicFamiliesAudit_LEAN_RC=0 / AXIOMS_RC=0
SignaturesAxioms_LEAN_RC=0 / AXIOMS_RC=0
HighestAxioms_LEAN_RC=0 / AXIOMS_RC=0
ZeroAxioms_LEAN_RC=0 / AXIOMS_RC=0
ROOT_VALIDATION_RC=0
```

The lock-held validation completed at **2026-12-08T14:01:32Z**, in **165
seconds**. These Lake job counts include cached dependencies; they are not
counts of new mathematical statements.

Actual root-target timings were:

| Root module | Time |
|---|---:|
| HolomorphicFamilies | 7.7 s |
| GaloisCovers | 5.5 s |
| GlobalFundamentalClass | 12 s |
| GlobalClassFormation | 33 s |
| K28QuadraticBackward | 11 s |
| HighestVectorsAndFiltration | 18 s |
| SquareIntegrability | 13 s |
| ZeroTerm | 17 s |
| ThetaInvariance | 6.9 s |

All 23 required expanded signatures and axiom reports were checked using only
the root artifacts. Every expected declaration was present, with no unexpected
name and no axiom beyond the standard three (modulo universe suffixes).
Source identity and the frozen source receipt were checked before compilation.

The older full aggregate, run from the original pre-patch sources, eventually
returned **1** and listed exactly the four subsequently repaired source
modules. It is baseline evidence only. A **new post-patch**
`K28Arithmetic.Audit` was then started to validate the full aggregate rather
than this selected batch. That separate follow-on aggregate returned **1**,
leaving `KernelFixes` (three reported errors) and `Characters` (six reported
errors, including a heartbeat limit and dependent unknown declaration). Those
two modules remain **NOT YET**; the RC0 receipt does not include them. The new
`smxes0ewr` repairs have not yet received coordinator acceptance.

The scoped migration validation is therefore complete for this batch, but the
main target `finrank ℤ Elkies28.Point = 28` remains **NOT YET**. The other
133,640 non-scalar rows, generation/saturation, exact integral kernel,
class-number comparison and final descent wiring remain open.
