# Production Kummer representation

The checked production sources are `proof/K28QuadraticRepresentation.lean` and the separate raw radical extractor `proof/K28QuadraticFixedField.lean`.

For a nontrivial quadratic ordinary ideal-class character, extraction produces a radical `α` in the true `classQuadraticH κ`, a field unit `a : Kˣ`, the square identity in that fixed field, and `K⟮α⟯ = ⊤`. The full identity theorem then identifies `galoisQZOfClassCharacter κ` with `New.quadQZChar a` on the entire absolute Galois group. It uses the prescribed fixed field, not an ordinary integer-class quotient or an assumed finite support.

The lead's complete current-source direct replay returned `QUADRATIC_REPRESENTATION_LEAD_RC=0` in 15553 ms. The two registered target modules then compiled successfully, ending `Build completed successfully (29587 jobs)`. All public `assert_axioms_only` results are exactly `[propext, Classical.choice, Quot.sound]`. The source itself carries those assertions, so raw replay `.txt` and dependency logs remain local, not part of this Git checkpoint.

The two Galois-action coercions needed the actual `AlgEquiv.restrictNormal_apply` and `AlgEquiv.smul_def`. Fixing-subgroup membership is obtained by applying `_root_.mem_fixingSubgroup_iff Gal(New.Ω/K)`; the element `g` is not an additional explicit argument. Earlier failed variants that omitted these exact coercions were not accepted proofs.

This completes the algebraic obstructor-to-radical bridge. It supplies no theorem that the radical is an associated unit, that a correction half-ideal is principal, that retained primes generate the ordinary square-class quotient, or that the localized evaluation kernel vanishes. It therefore changes no requested original rank result or remaining arithmetic obligation.
