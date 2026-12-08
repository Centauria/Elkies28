# Batch 10 — Characters compatibility repair

## Accepted scope

Accepted direction: `smxes0ewr`, member `m2`, direction `d1` (Characters).
This is a bounded migration/compatibility result, not proof of the complete
migrated arithmetic aggregate, `rank_elkies28`, ordinary generation, or the
remaining `PrimeError` declarations.

No GRH/RH assumption, external theorem, project axiom, `sorry`, `admit`,
`native_decide`, `opaque`, `unsafe`, or `implemented_by` is introduced.

Input source SHA-256:
`55c8823f5e5dc80587ae1f407be4fa31082be0916e3d4323abb913d54dd6df71`.

Adopted source SHA-256:
`dd296254cccbefff332d3d72c8b7022880c9c71adcaf04660f0a7a5b4af5dd2b`.

Exact patch SHA-256:
`115b698c0cab1e0b672027d5bf9d4e16b28a8cdb414c541446e4f5b4b9d88f7d`.

An explicit patch roundtrip reproduced the candidate byte-for-byte.

## Actual repair

Only `proof/Lib/PadicHodge/Characters.lean` changes. The public statements,
imports, assumptions, quantifiers, carriers and conclusions are unchanged.

1. `PolyKillsAt.isKilledBy_of_roots` explicitly evaluates `X ^ N - 1` using the
   existing ring homomorphism, converts the polynomial evaluations with
   `eval₂RingHom'_apply`, and applies `map_eq_zero_of_roots` with its polynomial
   and homomorphism arguments made explicit.
2. `isGoodAt_iff` and `PolyKillsAt.twist` evaluate `X - 1` and `X - C c`
   through the actual `eval₂AddMonoidHom` and `map_sub`, avoiding the
   non-matching raw `eval₂`/`eval₂_sub` rewrite path.
3. `jump_twist` derives positivity from its existing finrank-one hypothesis and
   uses `Module.finrank_pos_iff_exists_ne_zero` to obtain the nonzero Hodge–Tate
   map actually required. It no longer extracts an unused spanning vector.
   This removes the elaboration timeout by simplifying the proof, rather than
   by raising a resource limit.

The original evaluation rewrites and the preliminary nonzero-map formulation
failed. Those candidates are not counted as passing checks. No resource option
was added, and no theorem was replaced by a conditional wrapper.

## Coordinator replay, not member-cache acceptance

Copied sources were independently replayed against the current root artifacts
and pinned package artifacts. Fresh outputs replaced only private mirror
entries; member outputs were not accepted as evidence.

The copied-source and integration replay returned **RC 0** in approximately 55
seconds, including setup:

| Fresh source elaboration | Time | RC |
|---|---:|---:|
| `Characters` | 12.380 s | 0 |
| integration input `KernelFixes` | 9.072 s | 0 |
| `Grading` | 10.397 s | 0 |
| `WeilAction` | 7.833 s | 0 |
| `FiniteAction` | 6.555 s | 0 |
| direct consumer `AttachedRepresentations` | 3.800 s | 0 |
| expanded signatures/axioms | 2.307 s | 0 |

`AttachedRepresentations` is the only direct importer found by source import
search. The other files are integration dependencies, not additional scope
claims. These are fresh elaborations with cached root dependencies, not a
rebuild of the whole repository.

## Actual current-root Lake verification

The exact adopted source was also built in the root project with Lean 4.36.0.
The machine receipt is `ARITHMETIC_BATCH10-ROOT-VALIDATION.json`.

```text
CHARACTERS_ROOT_TARGETS_RC=0
Build completed successfully (18629 jobs)
CHARACTERS_AUDIT_LEAN_RC=0
CHARACTERS_AUDIT_PARSER_RC=0
CHARACTERS_ROOT_VALIDATION_RC=0
```

Actual root timings:

- `Lib.PadicHodge.Characters`: **12.0 s**;
- direct consumer `Lib.GaloisRep.Main.AttachedRepresentations`: **3.8 s**.

The lock's actual acquisition timestamp is **2026-12-08T15:20:11Z**. The Lake
job count includes cached dependencies and is not a theorem count. No full
post-batch aggregate return code is claimed by this component receipt.

## Expanded signatures and axioms

Six expanded-signature and axiom checks cover
`PolyKillsAt.isKilledBy_of_roots`, `isGoodAt_iff`, `PolyKillsAt.twist`,
`jump_twist`, `JumpsRelAt.twist`, and `localConditions_twist`.
All six reports contain only:

```text
propext, Classical.choice, Quot.sound
```

The root parser required exactly six reports, with no missing/unexpected names
and no elaboration errors.

## Remaining work

Adopting Characters exposed a subsequent failing arithmetic module,
`New.Reduction.Zeros.PrimeError`. The completed aggregate log contains five
elaboration errors in that module, plus Lake's final `build failed` line:

- `card_isPrincipalNormChar_eq`, a character-group cardinality rewrite;
- `inertiaDeg_eq_orderOf_of_abelian`, an explicitly typed `orderOf` argument;
- three errors in `sum_isPrincipalNormChar_mul_vonMangoldt`, including required
  finite character-group instances.

The failed preliminary candidate in
`.scratch/elkies28-prime-error-review/Candidate.lean` is not adopted. The live
`smxev7otx` run has two separate directions repairing these proofs; neither
had submitted at the time of this component checkpoint. A green batch build
therefore does not mean full migration is green.

Complete migration, the next complete arithmetic aggregate, the other 133,640
non-scalar rows, ordinary generation/saturation, exact integral kernel,
class-number comparison, final descent wiring, and rank 28 itself remain
**NOT YET**. The unrelated existing scalar log modification is not staged.
