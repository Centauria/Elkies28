# Rejected ordinary dimension reductions

The direct bound proved by actual ordinary integral rows is
`finrank(range ordinaryPiModTwo) ≤ 20`; see
`proof/K28OrdinarySemanticCompat.lean:248-273`.

It does not imply a lower bound on this range. In particular:

- a natural homomorphism of the ordinary 2-torsion subgroup into the ordinary
  square-class quotient can be zero on a `ZMod 4` factor;
- an ambient upper bound on the square-class dimension does not show that a
  possibly proper retained range covers it;
- even if both ambient and range dimensions are at most 20, the range need not
  be the whole space (for example, a 19-dimensional subspace of a 20-dimensional
  ambient space).

The investigator separately wrote a draft claiming the opposite implication.
Its elaboration failures were not accepted as evidence. During independent
rechecking, the generic abstract implication was seen to be invalid already:
a zero map does not become surjective merely because its range has dimension
at most the ambient dimension. Both newly generated draft files and any
suggested use of them were removed before Git integration. They have no
production imports or lake registration.

An ambient/range equality argument would need a genuinely separate lower
range bound, or a correct characterization of retained generation. Neither
has been inferred here. The remaining ordinary modulo-square generation and
full certified non-scalar localized-row inputs remain exactly as in the route B
endpoint. Neither a class-number/rank upper bound nor a bounded factorization
experiment by itself resolves them.
