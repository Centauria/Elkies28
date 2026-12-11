# Local residue characters and two-torsion independence

## Generic mathematical interface

`proof/K28ClassTwoTorsionCharacters.lean` supplies a conditional connector over
an arbitrary Dedekind domain `R` and its fraction field `K`.

Its **field-unit generators** `x : ι → Kˣ` are paired with actual fractional
ideals `J` satisfying `(x_i) = J_i²`. The generators are not assumed to be
integral units; if they were, the ideal-square equations would force every `J_i`
to be trivial and could not express nontrivial two-torsion classes.

The input `binaryUnitSquareCover u` says that every algebraic unit is
represented, modulo a **field-unit square**, by a binary product of the supplied
integral units `u`. It concerns the unknown unit produced by a principal class,
not the candidate family `x` itself.

`LocalResidueCharacter F` contains a subgroup `S : Subgroup Kˣ`, proofs that all
integral units belong to `S`, square-root closure `z² ∈ S → z ∈ S`, and a real
multiplicative map `S →* Fˣ`. Its `eval` is the ordinary Mathlib
`quadraticChar` of that finite-field unit. The local-unit subgroup at a height-
one prime is the intended mathematical instantiation. The square-root closure
is necessary to move from a product's local valuation to that of its root.

`binaryModularSquareCharacterSeparation x u` supplies, for each nontrivial binary
product and every allowed unit class, such a local character with explicit
membership proofs and **separating values**. Then the final theorem proves
injectivity of `binaryClassHom`: a principal product would give
`x_c = v·y²`; the unit cover gives `v·u_e = z²`; therefore the same local
character has incompatible equal and unequal square-class values.

This is not a hidden axiom or a record claiming the missing K28 arithmetic:
`S`, its membership data and the multiplicative character are still actual
inputs that must be constructed and checked. Two independent semantic reviews
caught and corrected two flawed intermediate interfaces. Do not use older
versions that demanded `x : ι → Rˣ`, or a ring hom `K →+* ZMod p`.

## Actual finite quotient maps

`proof/K28ModularFieldEmbedding.lean` proves, for an accepted
`K28RootDatum.Datum`:

- `Datum.quotientZModEquiv` identifies the quotient by its maximal ideal with
  `ZMod d.rationalPrime`, using the already verified `primeIdeal_absNorm`;
- `Datum.residueMap : 𝓞 K →+* ZMod d.rationalPrime` is a genuine ring map;
- `Datum.generator_sub_translatedRoot_mem` identifies its kernel on the theta
  generator; and
- `Datum.residueMap_theta` gives the corresponding translated-root residue.

These four declarations come from the actual root datum, not a replacement
polynomial or a new normalized field. A nonzero map of the **whole** number
field `K` to `ZMod p` is impossible; raw finite-field products must feed the
local residue-character interface with their genuine local membership and
multiplication proof, not be called full-field embeddings.

`proof/K28LocalResidueCharacter.lean` additionally constructs the canonical
valuation-one local-unit carrier and its reduction, identifies the local
residue field with the height-one quotient, and defines
`Datum.localResidueCharacter` on an actual root datum. Separate compatibility
theorems identify its character on global units with `Datum.residueMap`.
Thus the local constructor is real, not an arbitrary `L`; the particular
weighted-family carrier memberships and separation values are still NOT YET.

## Deliberate limits

No K28 square ideals, unit cover or separating local characters are
instantiated by this component. It therefore proves neither ordinary two-rank
20 nor `2^20 ∣ h`, and no actual `NumberField.classNumber K28Cubic.K` value.
It also supplies no exact regulator, saturation above 3, ordinary generation,
selector identification, unconditional global-index upper bound in Lean, full
odd-primary matrix theorem, final `hrows/hpi` kernel equality or `rank_elkies28`.
Those remain separate tasks.

## Replay

On the pinned project, using ordinary CPython 3.12 and native Lean/Lake:

```text
python -B research/elkies28-rank/checks/K28ClassTwoTorsionCharacters/replay.py --output .scratch/k28-local-character-public-NEW
```

No uv invocation, shell wrapper, Conda, third-party Python package, GP/BNF
candidate or required M4RI installation is needed. The two actual source files
are elaborated with raw `#print sig`, `#print axioms` and
`assert_axioms_only`. Then a focused Lake build includes the previous generic
square-ideal bridge and all three new modules, including the canonical local
constructor and its datum-specific compatibility lemmas. Imports use the pinned cache; this is
not a cold all-library replay, and projected job counts are not counts of newly
compiled theorems. Only a fresh output directory is accepted. Receipts, audits
and build outputs are private; no logs, build products, caches, binary data or
JSON manifests are committed.
