# Coordinator verification: ordinary and signed-minus coinduction

## Accepted scope

`smx62h1pg/m2`, direction d4, is accepted for the **coefficient dictionary
requested by the previous review**, not for the full arithmetic instance of
Lemma 4.21. It upgrades the coefficient part of R45/R53 but does not produce
the actual CM `(B^theta)^-`, `V'`, or `Nabla^-` presentation, raw/minus Selmer
identification, a Fitting member, unit, ERH, or rank conclusion.

The frozen source was independently replayed in
`.scratch/dk-sw-smx62h1pg-m2-coinduction-review`, exiting **0 in 279,139 ms**.
`replay-coefficient.sh` removes its build directory and rebuilds
`CoefficientBasis`, `CoefficientCoinduction`, `MinusCoinduction`, and
`InspectCoefficient`. All 15 reports contain only the three standard axioms.

## Mathematical checks

The general `UnitFrobeniusBasis.dualCoinductionEquiv` proves true inverse laws
between the algebra-linear and coefficient-linear Hom modules for arbitrary
modules `M`; no module basis or freeness is assumed. Its explicit
`liftEval = ∑ φ(d_i • m) • b_i` is proved algebra-linear, and
`dualCoinductionEquiv_naturality` proves compatibility with actual
precomposition on the presentation.

The ordinary group-ring specialization uses coefficient-at-one trace and the
inverse group basis. For the genuine `minusGroupRing O G c`, the construction
uses identity-coset trace and sign-normalized inverses. Off-coset trace kills
terms, each diagonal sign has square one, and the identity dual is separately
one to handle the case of a negative identity representative. Hence
`tr(dual_i * b_j) = δ_ij` without inverting two, and the resulting Frobenius
coinduction works for any commutative `O`.

The necessary instance assumptions are finite/decidable group data, `c*c=1`,
`c≠1`, and the ordinary scalar-tower/module structures. These are compatible
with the finite CM Galois groups of the source; no split/inverted-prime or
Hida hypothesis is inserted.

The retained minus basis is basis-only upstream material. Its full transposed
CM/Selmer instantiation, group-ring and presentation comparison, and further
normalized Fitting endpoint remain for the next arithmetic component.
