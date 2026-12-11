# Status: conditional modular-square-class connector

## What is proved

`proof/K28ClassTwoTorsionCharacters.lean` contains a fully elaborated theorem

`injective_binaryClassHom_of_unit_cover_and_modular_characters`.

For an arbitrary Dedekind domain and fraction field it takes:

- actual square equalities of supplied fractional ideals;
- a binary family whose products cover every algebraic unit **modulo a square
  in the field**; and
- for each nontrivial binary product and each allowed unit class, a genuine
  field embedding into `ZMod p` for which the two ordinary Mathlib quadratic
  characters differ.

It proves injectivity of the previously constructed `binaryClassHom`, with no
ordinary-generation, live BNF, GRH, raw-row equality or final-kernel assumption.
The proof uses the square relation to turn the unknown unit into one of the
supplied unit classes, and requires every character on a genuine square to be
one. `Map.ne_zero` shows that a field embedding never sends these field units
to zero.

The other public declarations are `embeddedCharacter`, the character
cancellation lemma, `binaryUnitSquareCover`, and
`binaryModularSquareCharacterSeparation`. The latter two are propositions, not
records pretending to contain the K28 arithmetic inputs.

## What this does not prove

This module does not instantiate K28 units, square ideals, embeddings or their
character values. It therefore proves neither `20 ≤ twoRank C`, `2^20 ∣ h`, nor
any numerical `NumberField.classNumber K28Cubic.K`. Those consequences require,
in addition, the actual arithmetic data. The generic-J version does not assert
an `ordinaryPrime` selector identity. The existing selector-specific interface,
ordinary generation and final `hrows/hpi` connector remain separate.

No global index proof, odd-primary matrix conclusion, unit saturation above 3,
exact unit index, true regulator, ordinary class number or `rank_elkies28` is
inferred from this file. There is no `sorry`, `admit`, `native_decide`,
`opaque`, `unsafe`, `implemented_by` or custom axiom.

## Replay and cache boundary

```text
python -B research/elkies28-rank/checks/K28ClassTwoTorsionCharacters/replay.py --output .scratch/k28-class-character-public-NEW
```

Direct Python 3.12 and pinned native Lean/Lake are the only dependencies. No
uv command, Conda or third-party Python package is used. The entry elaborates
the real source with raw `#print sig` and `#print axioms`, then applies
`assert_axioms_only` to all five public declarations; allowed dependencies are
exactly `{propext, Classical.choice, Quot.sound}`. It then runs focused
`lake build K28ClassTwoTorsionBridge K28ClassTwoTorsionCharacters`, using the
pinned import cache, not a fresh whole-library or whole-project replay.

Root replay completed from `2026-12-11T20:25:12.402731Z` to
`20:29:22.0705471Z`, exit code 0. Its private receipt is
`.scratch/k28-class-character-public-20261211-202512-323.receipt.txt`.
The five raw signatures and raw axiom reports are in
`.scratch/k28-class-character-public-20261211-202512-323/01-source-audit.stdout.txt`;
all five whitelist checks passed. Both dedicated module commands succeeded;
`Build completed successfully (21965 jobs)` includes cached dependencies, with
the new module and its `irArts` at the end, not 21965 fresh certificate
compilations. Build stderr was empty. The source audit took about 13.2 seconds.

Direct launcher RSS is not a genuine whole-worker or machine peak; this
small Lean component does not claim an independently measured native maximum.
No output log, generated audit, build/cache file, JSON manifest or binary is a
committed deliverable.
