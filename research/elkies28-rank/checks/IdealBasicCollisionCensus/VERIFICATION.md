# Verified scope: LowerBoundLocal / Ideal.Basic collision census

This dossier is a **bounded import/API inventory**, not a rank, generation, or completed aggregate proof.
It records the independently checked `smxfcuvit/m2` direction alongside the separate repair submission `smxfcuvit/m1`.

## Facts rechecked by the coordinator

- The real `K28Arithmetic` source closure has 9,288 local imports and 804 external examples of names outside the project.
- Of the migrated modules that can have a matching declaration suffix, 95 were examined semantically. `LowerBoundLocal` has 681 syntactic declarations.
- Exactly three **full source-declaration-name** collisions were found with the real imported `TauCeti.RingTheory.DedekindDomain.Ideal.Basic`: `comapOfNeBot`, `comapOfNeBot_asIdeal`, and `eq_maximalIdeal`.
- Exact full `pp.all` verification was run against fresh independent copies. The constructor and DVR lemma have matching type/body modulo alpha/private-helper names. The projection has different premises/term elaboration.
- The projection retains `simp` in both versions but old LowerBoundLocal's inferred `defeq/backward_defeq` attributes are not present in the migrated Basic declaration. It has fewer typeclass premises, while old specialized call-shape still compiles. Don't claim API identity.
- Thirteen axiom reports were independently parsed; each contains only `propext`, `Classical.choice` and `Quot.sound`.
- This is not an exhaustive count of Lean-generated declaration names. In particular the separate observed `factorClassGroupEquiv_K28.eq_1` cache interaction is outside this source-declaration census. It was not independently reproduced by the census member and is not asserted here to be solved by the census alone.

The actual repaired candidate was independently validated by `smxfcuvit/m1` and the coordinator, not by this inventory alone: `K28Arithmetic` and `K28Arithmetic/Audit` passed in the private mirror with eight actual Audit assertions and standard axioms only. Exact integration proof is a separate root-build receipt.

## Input/root provenance

- Current adopted LowerBoundLocal before repair: `ab0e34bdb22707625852df6de352a8f2c06e28e11d6a9071dbea10b187b54ee7`.
- Ideal.Basic unchanged: `ad0053f6c23ed93bea404ab514b9e04fc26c4db428b58e9b252acbc3a5583fec`.
- Later accepted ClassGroup/Base commit at audit: `c371d66a633225b302965bf586c5b21228329215`.

## Review evidence and setup correction

The coordinator used copied sources and a new mirror with 92,270 cached symlinks and 44 excluded targets, not member artifacts. Source/Probe inputs were compared byte for byte; six previously nested probe file paths were laid out as required by the supplied runner without changing probe text. Initial static parser argument errors, nested source-probe assembly, and compiler-lock waiting are not proof claims. A generic signature normalization script failed because a working-directory-dependent private prefix differed from the author's mirror path. The comparison JSON here was regenerated against both actual normalized logs under the same explicit replay-location-prefix policy; no declaration, source, or proof body was modified. `signature-comparison.json` records this precisely.

`validation-result.json` is the passing result from the coordinator's subsequent validation run. The full K28Arithmetic flags in *this census* remain false; they were checked later by the separate repair replay.

## Files

- `CENSUS.md`: detailed source/import paths, declarations, scope, known remaining limitations.
- `closure-collisions.json`: reproducible source-graph census and hashes.
- `source-context.json`: hash/source context for the independent Lean validation.
- `signature-comparison.json`: independent normalized `pp.all` semantic comparison and the root-directory correction.
- `next-blocker.json`: separately observed cache-sensitive generated-`eq_1` failure boundary.
- `VERIFICATION.md`: this consolidated coordinator scope description.

No `.log`, `.olean`, member `.lake`, relocation root, or build product was copied into this retained code directory.
