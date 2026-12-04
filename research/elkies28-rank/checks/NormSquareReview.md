# Review: norm filtering and the local-condition dimension matrix

## Verdict

Two `smx41rtfi` submissions are accepted **only as scoped components**.  They do
not compute `NormRestrictedSelmer`, do not prove its numerical upper bound, and
do not prove `rank_elkies28`.  The exact target remains open.

## 1. Odd-degree norm and scalar square classes (m1)

`formal/NormSquareSplitting.lean` is byte-identical to the submitted source:
`0b6976b4f3c996d24c09110b4d163ae9a932d8c0b5b2feed128b820606266fb2`.
For a finite extension `K/Q` of odd degree it proves:

* a rational `c` is a square in `K` iff it is a square in `Q`;
* `N(c) = c*s^2` for an explicit rational `s`;
* the norm on rational square classes is surjective;
* `IsSquare (N(c*y)/N(y)) ↔ IsSquare c` when `N(y) ≠ 0`;
* the cubic specialisations used with `K28Cubic.finrank_K`.

The nonrational-square case factors `X^2-C c` through `minpoly Q y`.  A
nonrational root would give degree 2 and `minpoly.degree_dvd` would make the
extension degree even.  The norm statements only use `norm_algebraMap` and
odd-power algebra, including zero/nonzero denominators correctly.

Independent verification:

* Lean 4.33.1 rebuild: exit 0, 3.15 s, all seven declarations have only
  `propext`, `Classical.choice`, and `Quot.sound`.
* Both concrete K28 examples in `k28use.lean` compiled against the existing
  K28 cubic olean; after export, `checks/NormSquareK28Use.log` records the
  persistent-module check.
* `checks/NormSquareFilterDims.log` recomputes the arithmetic `26+2+1=29`,
  `12+1=13`, and `29-13=16`.

**What is conditional rather than formalized:** the full S-unit norm theorem,
`|S_K|=26`, identification of the literal bad-place set with the twelve-prime
list, the ambient unit dimensions, and transfer from the generic S-integral
closed group to the actual norm-restricted object.  `BKLocalConstants.badData_length`
only checks the supplied list, not the missing actual-set cardinality theorem.

Under those separately stated standard inputs, the norm-kernel on S-unit square
classes has dimension 16 and the intersected closed model has bound
`16 + g_S`, where `g_S` is the 2-rank of the **localized** class group.  Thus
`16 + g_S <= 28` would need `g_S <= 12`; the existing `g_S <= g <= 20` alone is
insufficient.  This is a precise diagnostic and a new computation target, not a
numeric Selmer bound.

## 2. Common-kernel and block-sum rank (m3)

`formal/LocalRankMatrix.lean` is byte-identical to the submitted source:
`6d5a552ebcc83e475462c0c7c530aacdd5882cc4395465e9ae19caeb6218d696`.
It identifies the common kernel with the kernel of the evaluation map, proves
rank-nullity on this kernel, and gives the rank lower bound when a target kernel
dimension is specified.  The explicit section `sigBlocks` proves surjectivity of
block sums for the 26-to-12 place pattern, producing rank 12 and kernel dimension
14 rather than the incorrect `26-26=0`.  Additional conditions cannot reduce
the dimension of a subspace on which all their functionals vanish.

Independent verification:

* Lean 4.33.1 rebuild: exit 0, 2.70 s; all 16 axiom reports are standard.
* An independent integer-bit GF(2) rank calculation agrees on
  rank 12/kernel 14, with a generic-matrix control.
* Persistent source rebuilds and axiom logs are `checks/LocalRankMatrix.log`
  and `checks/NormSquareSplitting.log`.

The combinatorial `piBlocks` theorem uses the external bad-prime splitting shape
only as an input to a dimension example.  It proves nothing about the actual
many-valued local norm functionals or their rank inside NormRestrictedSelmer.

## 3. Interface obligations retained by the verdicts

1. `H1`: identify actual norm valuations with the block-parity system,
   including residue degrees and all places above the bad set.
2. `H2`: derive the class-group part and the finite S-unit presentation for the
   actual projected factor, rather than treating an arbitrary closed model as
   the canonical Selmer group.
3. `H3`: evaluate the genuine local Kummer images or compute the localized class
   rank sufficiently sharply to replace some of those local conditions.

The candidate arithmetic `16+g` and statements about eight remaining local
conditions are therefore not main-goal theorems.  The separate localized-matrix
computation is recorded in `LocalizedClass/README.md`; it must not be promoted
past its own conditional scope.

## 4. Recovered strictness and exact-gain component (m5, unreported artifact)

The member ended without a submission, so this is a coordinator recovery, not a
swarm acceptance.  `formal/NormBoundary.lean` is byte-identical to the recovered
`04978a6ed0cbfbbaf18174e5afce366265bc1b0e801d2eb65068f390148be72b` artifact and
was independently rebuilt twice (3.36 s and the subsequent persistent build).

The constant `-1` is a square class in the closed `selmerGroupA`: every local
condition is vacuous because `valuationOfNeZero(-1)=1`.  Its cubic-algebra norm
is `-1`, not a rational square.  The compiled theorem therefore really does
prove `E28.normRestricted_lt_selmerGroupA`; it assumes no discriminant
factorization or class-group input.  Quantitatively,
`E28.card_normRestricted_mul_two_le` proves that the restriction excludes at
least one power of two.

`Gain.ker_normOnSelmer` identifies the norm map's kernel with the restricted
subgroup, and `Gain.card_selmer_eq` applies the quotient-kernel/range cardinality
formula and `subgroupOfEquivOfLe`.  This proves exactly
`|selmerGroupA| = |NormRestrictedSelmer| * |normImage|`; it is not merely a
rank-bound narration.  `ker_normRestrictedMu` separately rechecks that the
bounded Kummer map still has exact doubling kernel.

All 13 principal outputs plus nine imported-chain outputs, including
`OMA.solution` and `rank_elkies28_eq_28_of_dim_le_28`, have only the standard
three axioms.  Receipts: `checks/NormBoundary.log/.time`.

The board's proposed conclusion that the only consistent value is `g_S=12` is
**not accepted**.  A conditional candidate bound `dim ≤ 16+g_S` and a lower bound
28 would only force `g_S≥12` if the upper bound were below 28.  They do not
prove `g_S≤12`; that is precisely the missing arithmetic.  Likewise, a norm
image supported inside the finite rational S-unit group does not evaluate that
image or discharge actual field/factor/Selmer identifications.
