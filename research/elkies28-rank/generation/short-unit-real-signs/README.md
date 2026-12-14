# Lean classification of the short Kummer candidates

## Scope

`proof/K28ShortUnitPositivity.lean` gives an exact real-embedding sign
certificate for the original 22 elements
`Elkies28.K28ActualTwoTorsionShort.shortUnit i`. These are field units (the
nonzero elements of K28Cubic.K), not automatically units of its ring of
integers. The file does not construct an ordinary Hecke character, prove
factor-base generation, or bound the original Elkies curve rank.

The exact classification is

- total positivity: `[0,1,2,3,5,6,7,8,12,13,14,15,17,18]` (14 elements);
- not totally positive: `[4,9,10,11,16,19,20,21]` (8 elements).

In particular,
`Elkies28.K28ShortUnitPositivity.shortUnit_totallyPositive_iff_mem_positive i`
states
`New.IsTotallyPositive (shortUnit i : K28Cubic.K) ↔ i ∈ positiveShortIndices`.
The other eight cases really refute total positivity of the displayed radicals;
this is not merely a failure to find a positive sign estimate, and is not a
statement that some other representative cannot be used for a different root.

## Formal method

The proof reuses the exact three-real-root classification and integer brackets
in `proof/K28KummerTotalPositivity.lean`; it does not insert floating-point
root approximations as assumptions.

`realEmb_xi` evaluates the actual generator
`(theta^2-k*theta-2*xiD)/c1` at every root-selected real embedding. It uses
the existing AdjoinRoot lift evaluator and the `map_ofNat` compatibility.
`realEmb_shortUnit` then gives the actual quadratic numerator
`(a*c1-2*c*xiD) + (b*c1-c*k)*r + c*r^2`, divided by c1, for a short integer
triple `(a,b,c)`. The integer-theta image is separately identified with the
selected AdjoinRoot real root before rewriting.

The sign certificate is a Taylor inequality at the interval midpoint:
`|linear-error + quadratic-error| <= w*|derivative(mid)| + w^2*|c|`, where
`w=(upper-lower)/2`. `quadMargin` records the right-hand side. The 42 positive
and 24 negative interval inequalities are discharged directly using the
literal short coefficients and the existing integer root brackets. Enlarging
or subdividing the root intervals is not part of the Lean proof.

Earlier local Python/Sturm experiments were discovery only, including the
observed rank 14 of the positive-column submatrix of the 20 by 22 residue bit
matrix. They are not used as Lean axioms, nor as an ordinary class-group rank
or generation assertion.

## Verification

The registered command is

```text
lake build K28ShortUnitPositivity:leanArts
```

Both direct `-j1` source replay and the registered build returned 0 before the
component was packaged. The build checks eight `assert_axioms_only`
assertions, including the final complete classification. Every one uses only
`[propext, Classical.choice, Quot.sound]`. The retained local auxiliary
`registered-final.stdout.log` records the actual signatures and assertions;
large dependency outputs and temporary result logs are deliberately not part
of this component's commit.

No `sorry`, new axiom, `native_decide`, unsafe mathematical proof, GRH, or
class-number assumption is used. Positivity alone does not supply finite-place
support or ordinary modulo-square generation. The next ordinary-arithmetic
obligation is unchanged, and is not reduced to this classification interface.
