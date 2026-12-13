# Recheck: what the imported ordinary two-rank theorem does not give

This review is based on the actual imported sources, not on a commit name or a
reported class-number equality.

`Elkies28.K28ShortSquareRank.card_le_twoRank_add_two` in
`proof/K28ShortSquareRank.lean:125-133` bounds the size of the chosen family of
square ideals by `ClassCount.twoRank C + 2`. Its `binaryClassHom` is a map from
the binary coordinates on the **selected 22 ideals** into the ordinary class
group. Its kernel dimension is at most two. Consequently at least 20 of those
22 selected class vectors survive with an independent family of total size 20.

The ordinary-rank-value theorem at `proof/K28ActualTwoTorsionShort.lean:2128-2132`
therefore proves
`20 ≤ ClassCount.twoRank OrdinaryClassGroup28` and
`2^20 ∣ NumberField.classNumber K28Cubic.K`, with no hidden ordinary-generation
or integer-relation assumptions. The proof explicitly says it is not a claimed
exact class number.

The `22×22` character matrix and its inverse in
`proof/K28ShortCharacterRank.lean:67-94` detect non-squares in the listed binary
products. They do not list every ordinary class, or test every ordinary ideal
class. The Dirichlet square-unit cover bounds the kernel of the chosen family;
it does not bound the entire ordinary square-class quotient by twenty without
another ambient upper-bound theorem.

This is crucial for route B, since `proof/ClassCountIndexReduction.lean:84-95`
defines `ClassCount.twoRank C` using the two-torsion subgroup `C[2]`.
The natural map from that subgroup to `C/2C` need not be surjective. For example,
for `C = ZMod 4`, its two-torsion element is twice the generator, hence already
lies in `2C`; the natural map to the mod-two quotient is zero. This is only an
abstract finite-group obstruction, not a statement about the actual K28 group.

Accordingly:
- equality of the ordinary torsion-rank with a list's rank does not show that
  the list spans the whole quotient;
- from a separately proven dimension-20 retained image, a lower bound ≥20 on
  ordinary rank is insufficient to force that image to equal the quotient;
- a genuine ambient rank-20 upper bound could matter later, but it is not the
  imported result.

A conditional unit-index-one/regulator equivalence seen in the read-only
route-A drafts has likewise not been imported and supplies no genuine retained
ordinary-prime representative. This review adds no Lean theorem, no class number
and no generation claim. It explains why precise factorization/representative
work remains necessary. The bounded Wolfram norm-representative attempt in
`norm-representative-probe.md` returned only its timeout marker, and therefore
leaves this obstruction open.
