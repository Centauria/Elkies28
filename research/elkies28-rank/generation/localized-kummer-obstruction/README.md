# Localized ordinary Kummer obstruction

## Theorem

`proof/K28LocalizedKummerObstruction.lean` proves
`Elkies28.K28LocalizedKummerObstruction.exists_kummer_obstructor_of_mem_ker`.

A nonzero character χ in the actual kernel of `characterEvaluation` produces an
ordinary quadratic class character κ on the original `K28Cubic.K` class group,
with κ²=1 and κ≠1, and a genuine field unit a and associated quadratic root α.
The theorem supplies all of the following:

- the true root identity α²=a in `classQuadraticH κ` and K⟮α⟯=⊤;
- the complete ordinary Galois/Kummer equality
  `galoisQZOfClassCharacter κ = New.quadQZChar a`;
- total positivity of a;
- even log-valuations at every non-dyadic finite place;
- local squareness at every actual prime in `smallKPlaces`;
- local squareness at every one of the 92638 retained `ordinaryPrime j` ideals.

The construction uses the existing ordinary pullback, strong global Kummer
identification, ordinary positivity and unrestricted finite-place splitting.
The K28 embedding is the existing explicit
`local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra`.
There is no attempt to pretend that the original field type is definitionally
the normalized factor field.

The input `χ ∈ LinearMap.ker characterEvaluation` remains explicit. This is
not a proof that the kernel is bot, that ordinaryPiModTwo is surjective, or that
another coordinate family generates the class group. In particular, `a : Kˣ`
is a field unit/nonzero field element, not automatically an S-unit or a member
of a fundamental-system unit basis. The correction class is not erased.
No integral ordinary row equality or ambient ordinary square-class rank upper
bound is asserted.

## Verification

Lead direct full-file `lake env lean -j1` replay returned 0 in 30559.6603 ms.
The printed theorem signature is the exact statement above. The strict
`assert_axioms_only` check contains only
`propext`, `Classical.choice`, and `Quot.sound`.

The registered `K28LocalizedKummerObstruction:leanArts` build also returned 0
in 48929.6577 ms on the same source hash, with the same strict axiom assertion.
It ended `Build completed successfully (36483 jobs)`, including cached
dependency replay.

Verified source SHA-256:
`E6E7075FB2DCD00289D4341DACEE602891A15EA40578DFC8943BDC3E28E2CBF1`.

The local `.stdout.log`/`.result.txt` files record the replay and registered
build receipts. Per the explicit user policy they are kept for local inspection
but are not added to a commit without case-by-case confirmation.

## Scope and next step

The remaining task is to recover the corresponding ordinary and small-localized
class character from this root, preserving the actual F2 lifting and normalized
factor transport. A separate scoped recovery task is investigating that bridge;
its agent reports are not accepted as verification without lead replay.
Global generation and the complete certified-row family remain open.
