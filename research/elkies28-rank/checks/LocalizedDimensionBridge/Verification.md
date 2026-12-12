# Verification record

## Source positions

- `V0` is the quotient modulo doubles of the **smallPlaces** additive class group.
- `V` is the quotient modulo doubles of the **fullPlaces** additive class group.
- `smallToFullModTwo : V0 →ₗ[ZMod 2] V` is the linearization of
  `CoreExact.inducedMap (CoreExact.integerClassExtension FactorField smallPlaces_subset_full)`.
- Surjectivity is proved by composing `QuotientAddGroup.mk'_surjective` with
  `CoreExact.integer_extendedHom_surjective`.
- The native Mathlib rank formula is
  `LinearMap.finrank_range_add_finrank_ker (f) : finrank K (range f) + finrank K (ker f) = finrank K V`.
  After rewriting by `LinearMap.range_eq_top.mpr smallToFullModTwo_surjective`,
  the left summand is the finrank of the target. Rewriting only then by
  `ker_smallToFullModTwo` and `Elkies28.K28Final.dimW_eq_two` gives
  `finrank V + 2 = finrank V0`. In particular, no `ker = span` equality is
  treated as a dimension identity by itself.
- The numeric class-rank theorem is
  `classTorsionRank2_full_le_small_sub_two :`
  `classTorsionRank2 (fullPlaces.integer FactorField) ≤`
  `classTorsionRank2 (smallPlaces.integer FactorField) - 2`.
- The thirteen-bound theorem has hypothesis
  `classTorsionRank2 (smallPlaces.integer FactorField) ≤ 15` and conclusion
  `classTorsionRank2 (fullPlaces.integer FactorField) ≤ 13`.

## Commands and real return codes

Chronological evidence, all from this worktree:

1. `lake --help` — RC 0: installed Lake 5.0.0, Lean 4.36.0.
2. `lake -j 1 env lean proof/K28LocalizedDimensionBridge.lean` — RC 1:
   `error: unknown short option '-j'` (Lake-level syntax, not proof syntax).
3. `lake -j1 env lean proof/K28LocalizedDimensionBridge.lean` — RC 1:
   same Lake-level error. The attached Lean CLI `--help` accepts `-j1` as
   the thread option after `lean`.
4. `lake env lean -j1 proof/K28LocalizedDimensionBridge.lean` — **RC 0** after
   the corrected source signature at lines 78–96 was in place. The Lean output
   reported the exact seven declaration signatures listed by `#print sig` in
   the source, and every queried theorem depended only on:
   `[propext, Classical.choice, Quot.sound]`. No `sorryAx` appeared.
   The only diagnostics were style hints for the two `Fintype.ofFinite` `letI`s.
5. `lake env lean -j1 proof/K28LocalizedDimensionAudit.lean` — RC 1:
   unknown module prefix `K28LocalizedDimensionBridge`, because the bridge
   `.olean` had not yet been generated. The manifest globs were added by lead
   afterwards.
6. `lake build K28LocalizedDimensionBridge` — RC 1. This Lake version lacks a
   global `-j` option, so the command did not enforce single-job scheduling.
   Lead concurrently owned the audit build, so this job was not restarted.
   Final error was in an external certificate module:
   `P17RowProduct.olean: no such file or directory (error code: 4058)`;
   the summary listed only `P17RowProduct` among required failures.
7. A later attempt to capture the direct Lean log encountered an import
   `P17Chi110Root8Full` missing while the build output was changing; RC 1.
   It was stopped together with all other shared-output work. See
   `bridge-lean.log`. This occurred after the successful RC 0 source check and
   did not report an error in either B1 declaration body.

Following lead coordination, no further Lake build or shared-output typecheck
was launched while lead built `K28LocalizedDimensionAudit`.
## Lead integration

After restoring the missing build-cache inputs byte-for-byte and eliminating the
concurrent output writer, lead ran
`lake build K28LocalizedDimensionAudit:elabArts`: **RC 0**. The strict
`assert_axioms_only` audit covers the six exported bridge declarations. This
build regenerated the small-to-full bridge olean; successful build implies the
bridge elaborated again from its source.

The restored caches came from `D:\Spaces\Lean\Elkies28\.lake\build` (read-only)
and matched the same Lean/Mathlib versions; the success is not a re-derivation
of the large certificate certificates themselves.

Status: B1 is proved on the genuine small/full `S`-integer types. It does not
establish the remaining `g(smallPlaces) ≤ 15` arithmetic input, nor B0.
