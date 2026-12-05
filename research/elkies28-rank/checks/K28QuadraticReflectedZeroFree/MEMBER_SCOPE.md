# D6 bounded producer: reflected K28 zero-free strip

## Result

`K28QuadraticReflectedZeroFree.lean` proves, with the standard permitted axioms only:

1. For every number field `F`,
   `ElkiesAnalyticInterface.P_ne_zero_of_re_pos_of_re_lt_one_div_32` gives
   `P F s ≠ 0` when `0 < s.re` and `s.re < 1/32`.
2. `ElkiesAnalyticInterface.criticalStrip_zero_re_bounds_of_pinned` confines every zero of the pinned meromorphic Dedekind continuation in the open critical strip to `1/32 ≤ ρ.re ≤ 31/32`.
3. These are instantiated at the literal `K28Backward.classQuadraticH κ` by
   `K28Backward.k28_classQuadraticH_poleRemovedZeta_ne_zero_of_re_pos_lt_one_div_32` and
   `K28Backward.k28_classQuadraticH_critical_zero_re_bounds`.
4. For a nonprincipal quadratic class character, the actual Artin--Hecke factor is proved nonzero in the same strip by
   `K28Backward.k28_classCharacter_artinHeckeL_ne_zero_of_re_pos_lt_one_div_32`.
5. `K28Backward.k28_ray_class_nonvanishing_of_re_pos_lt_one_div_32` produces the backward-dictionary modulus-one ray character, its exact prime evaluations and Artin--Hecke identity, and nonvanishing for `0 < Re s < 1/32`.

## Proof

The existing permitted theorem gives `P F z ≠ 0` for `31/32 < z.re`. For `0 < s.re < 1/32`, take `z = 1-s`. If `P F s = 0`, the continuation identity `P F s = (s-1) Zc F Λ s`, together with `s ≠ 1`, gives `Zc F Λ s = 0`. Since `s.re > 0`, multiplication by the nonzero gamma factor yields `Λ s = 0`. The completed functional equation gives `Λ (1-s) = 0`, hence `Zc F Λ (1-s) = 0`, and the continuation identity at `1-s` gives `P F (1-s) = 0`, contradicting `(1-s).re > 31/32`. The critical-zero bounds combine this reflected strip with the original right strip. The Artin factor result uses the already accepted degree-two entire factorization: vanishing of the nonprincipal factor forces `P (classQuadraticH κ)` to vanish.

This is a new nonzero reflected strip and a critical-zero localization. It is not just an alias, a hypothesis wrapper, or another `P = ...` factorization.

## Exact remaining gap

Nothing here proves GRH, BDF generation, `hg`, or the missing half-plane input. In particular, for each selected nonprincipal quadratic `κ`, the theorem still needed by the current Landau/BDF route is

```lean
∀ {ρ : ℂ}, 1 / 2 < ρ.re →
  ElkiesAnalyticInterface.P (K28Backward.classQuadraticH κ) ρ ≠ 0
```

After the existing `Re > 31/32` result, the unresolved part is the band `1/2 < ρ.re ≤ 31/32`. The new left-strip result does not discharge that band. No dim-W declaration or independence evaluation was touched.

## Fresh compile and audit

Run from `.ultramath/smxaszk7i/m7`:

```sh
bash run.sh final
```

The script obtains the base path using `lake env printenv LEAN_PATH` in `.scratch/dk-sw-layer-36/source`, verifies exactly 14 base entries, rejects `/opt` Mathlib/Lean paths, and invokes only `leanprover/lean4:v4.36.0` with `-j1` under `flock 9` on `.scratch/dk-sw-layer-36/compile.lock`. Additional path entries are the private output directory and three named accepted coordinator replay caches (`quadratic-bdf-replay-v1`, `review-current-submissions/m3`, `review-real-sign-fixed-v2`). Only the six-declaration source in this directory was freshly compiled by m7; those dependency caches were adopted, not rebuilt here. No 67-column, 1351-module, or whole-tree replay was run.

Final raw command/metadata: `logs/final.command.txt`.

Final raw signatures and axiom output: `logs/final.log`.

Final result: UTC `2026-12-05T19:38:46Z` to `19:38:49Z`, exit 0, wall 3 seconds. All six `#print sig` commands succeeded and all six `#print axioms` reports are subsets of `{propext, Classical.choice, Quot.sound}`. The static gate found no `sorry`, `admit`, `native_decide`, custom axiom, `External.*`, `opaque`, `unsafe`, `extern`, or `implemented_by` token in the retained source.

Fresh source SHA-256: `2ae76580c2ce0eac0b59d88e1ebb33f0f5f26fc6e3cd272fb3cd36e30cb05d70`.

Fresh private olean SHA-256: `64d7d55d59b6cea58df1d958d949ee553a91fd733d86e91cd895d651843d8eab`.
