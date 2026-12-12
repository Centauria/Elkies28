# Selective ordinary two-rank component

## Provenance and exact scope

The 16 source modules in this component were selected from read-only repository
`D:\Spaces\Lean\Elkies28`, commit
`fdd083f01d7d5d57a4dbafa43b730011173e3526`, into the independent route-B
worktree and branch `local/k28-localized-mod2`.

They are `K28ClassTwoTorsionBridge`, `K28ClassTwoTorsionCharacters`,
`K28UnitSquareCover`, `K28RealUnitSquareCover`,
`K28ConcreteUnitSquareCover`, `K28UnitCharacterCover`,
`K28ModularFieldEmbedding`, `K28LocalResidueCharacter`,
`K28DatumRawResidue`, `K28CheckedCharacterPrimes`, `K28IntegralTriple`,
`K28ZModBinaryPower`, `K28ShortCharacterRank`, `K28ShortSquareRank`,
`K28SquareIdealPair`, and `K28ActualTwoTorsionShort`, each as `proof/<name>.lean`.
No common existing mathematical source was replaced, and no full matrix/ordinary
presentation branch was merged. Git blob hashes with path-aware text filters
match the selected source commit; local lossless newline normalization does not
change the blob hashes.

## Actual validation

`lake build K28ActualTwoTorsionShort:leanArts` completed successfully in this
worktree. The saved log `ported-build.stdout.log` ends at line 3201 with
`Build completed successfully (21993 jobs).` Lines 3192–3200 print the actual
statement and a passing strict `assert_axioms_only` check using exactly
`propext`, `Classical.choice`, `Quot.sound`. The large Lake job count includes
replayed dependencies, not that many expensive computations initiated by this
port.

The theorem is in `proof/K28ActualTwoTorsionShort.lean:2128-2132`:

```lean
Elkies28.K28ActualTwoTorsionShort.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber :
  20 ≤ ClassCount.twoRank Elkies28.K28IntegralKernelObstruction.OrdinaryClassGroup28 ∧
    2 ^ 20 ∣ NumberField.classNumber K28Cubic.K
```

It establishes a genuine lower bound and divisibility, not equality of the
class number, ordinary generation, integral surjectivity, or a completed
localized evaluation generation argument.

## Why this does not close B5

Given all ordinary row relations, `proof/K28OrdinarySemanticCompat.lean:320-330`
bounds the dimension of the retained `ordinaryPiModTwo` range by 20. A whole
ordinary square-class quotient of dimension at least 20 plus a subspace of
dimension at most 20 do not imply that the subspace is the whole space. An
attempted `omega` derivation of the quotient's zero dimension correctly failed
with an explicit countermodel. That file was removed and is not part of this
component.

The 22 explicit square-root ideals give at least 20 directions in the full
ordinary class group via their character and square-cover arguments. The current
sources do not prove their membership in the retained-prime image, nor select a
20-dimensional independent subfamily inside it. Fresh residue-character tags
(`rawColumn 92945` and above) are not raw matrix coordinates. See the detailed
audit `research/elkies28-rank/generation/b5-explicit-torsion-image.md`.

This component is therefore retained as a potentially useful real arithmetic
lower bound, kept semantically separate from the remaining B4 row relations and
B5 generation obstruction.
