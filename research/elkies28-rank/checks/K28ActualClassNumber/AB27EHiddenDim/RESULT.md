# AB27 — Unconditional hidden-character dimension from E's mod-two generation

## Statement

The A-side hidden-character dimension is zero, using E's cross-branch
unconditional mod-two generation theorem:

```lean
theorem k28_hiddenDim_eq_zero_unconditional :
    Elkies28.K28HiddenCharacterBasis.hiddenDim = 0
```

The proof is the two-line composition

```lean
Elkies28.K28HiddenDimension.hiddenDim_eq_zero_of_surjective
  Elkies28.RouteE.hgen_routeE_unconditional
```

where E's theorem has type

```lean
Elkies28.RouteE.hgen_routeE_unconditional :
  Function.Surjective
    (K28OrdinarySemanticCompat.ordinaryPiModTwo
      K28OrdinaryPresentation.ordinaryPrime)
```

No `hrows`, `hgen`, `hpi`, `hcard`, class-number bound, determinant, or
additional axiom is assumed.  The only external input is E's already built
`RouteE.OAIERH` olean, whose theorem is installed in the E workspace and is
not yet part of A's public lakefile dependency closure.

## Verification boundary and source identity

- E workspace: `D:\Spaces\Lean\Elkies28-line2`, HEAD
  `17065de78a56ba0d20a7b5306f5c1b124f4c0e58`.
- A source `K28OrdinarySemanticCompat.lean`, `K28OrdinaryPresentation.lean`,
  `K28Cubic.lean`, and the audit module are definition-compatible with the
  versions used by E's `RouteE.OAIERH`; the first three git blob hashes were
  checked equal:
  - `K28OrdinarySemanticCompat.lean`: `5001e3f82d02dd936c6d4f1ad0222fd71a7b6bff`
  - `K28OrdinaryPresentation.lean`: `4123d616ca8b6b6d3fc3808600ce8f455f013af1`
  - `K28Cubic.lean`: `436874727725c6114f04ccf1834bc34e8ca93271`
- A's `K28HiddenCharacterBasis.lean` and `K28HiddenDimension.lean` were freshly
  elaborated against E's Lean environment into
  `.scratch/k28-e-hgen-01/` (so that their imported definitions coincide with
  those in E's `RouteE.OAIERH` olean).
- `research/.../AB27EHiddenDim/Integration.lean` was then elaborated with
  `LEAN_PATH` containing the fresh overlay, E's `lake env` search path, and a
  new output directory.  It is deliberately **not** added to `lakefile.toml`
  until E is publicly integrated into A.

## Build and audit

Environment:
- Lean 4.36.0, pinned Mathlib; E workspace's `lake env` LEAN_PATH.
- `LEAN_NUM_THREADS=1`, `lean -j1 -s65536 -M14000`.
- `RunLimited.py --limit-mib 24576 --cpu-rate 20`.

Command (from `D:\Spaces\Lean\Elkies28`):

```powershell
$base = (lake env pwsh -NoProfile -Command 'Write-Output $env:LEAN_PATH' | Select-Object -Last 1).Trim()
$env:LEAN_PATH="$out;$base"
lean -j1 -s65536 -M14000 --root proof -o "$out\K28HiddenCharacterBasis.olean" proof\K28HiddenCharacterBasis.lean
lean -j1 -s65536 -M14000 --root proof -o "$out\K28HiddenDimension.olean" proof\K28HiddenDimension.lean
$env:LEAN_PATH="$auditOut;$out;$base"
lean -j1 -s65536 -M14000 --root . -o "$auditOut\Integration.olean" research\elkies28-rank\checks\K28ActualClassNumber\AB27EHiddenDim\Integration.lean
```

- `.scratch/k28-e-hgen-01` compiled fresh `K28HiddenCharacterBasis` (all
  raw axioms standard) and `K28HiddenDimension` (built successfully).
- Final independent audit `.scratch/k28-e-hgen-02/audit2.log`:
  - RC 0, `PEAK_JOB_BYTES=18,627,219,456`, `ELAPSED_SECONDS=22.838`.
  - Raw output:
    - `Elkies28.RouteE.hgen_routeE_unconditional` axioms:
      `[propext, Classical.choice, Quot.sound]`
    - `k28_hiddenDim_eq_zero_unconditional` axioms:
      `[propext, Classical.choice, Quot.sound]`
    - `assert_axioms_only` passed for
      `k28_hiddenDim_eq_zero_unconditional`.

## Impact and limits

- This is a genuine Lean kernel check of unconditional `hiddenDim = 0` **using
  E's built `RouteE.OAIERH` olean**; it is not yet a theorem of A's normal
  `lake build`, because E is not merged into A.
- Once E is publicly integrated, this check can be moved into `proof/` and
  added to `lakefile.toml` as the permanent unconditional hidden-dimension
  theorem.
- It does not by itself prove `Nat.card Presented = 2^20`, the integer global
  index certificate (A6), the B aggregate terminal (A5), or the exact ordinary
  class number (A7).  In particular, E's `hgen` removes `hgen` as a premise but
  does not provide the class-number upper bound or the primitive
  determinant/index data.
