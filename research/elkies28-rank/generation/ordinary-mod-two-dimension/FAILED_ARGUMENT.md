# Rejected ordinary dimension shortcut

A candidate `proof/K28OrdinaryModTwoDimension.lean` was tested and removed; it
was never registered or committed.  Its actual attempt 1 returned RC=1 after
45.7576457 seconds and did not establish the two surjectivity/rank statements.

The existing and valid theorem
`TwoRankQuotient.finrank_quotient_range_eq_twoRank` in
`proof/ClassCountIndexReduction.lean:757-786` proves `dim C/2C = dim C[2]`
for a finite commutative group via the cardinality of the doubling sequence.
The natural induced map from `C[2]` to `C/2C` need not be injective.  These
statements are not contradictory, and the latter is not a defect in the proof.

The attempted use of this fact was nevertheless insufficient.  A lower bound
`20 <= dim C[2]` gives only a lower bound on the whole quotient.  All-row
semantics gives an upper bound on `range ordinaryPiModTwo`, not a lower bound
on that image and not an upper bound on the whole quotient.  For example, a
20-dimensional proper image inside a 21-dimensional ambient is compatible with
these inequalities.  One cannot invoke `Submodule.eq_top_of_finrank_eq`
without the missing equality, nor deduce that equality from rank-nullity on
the 92638-dimensional domain.

No new generation, whole-class-number, unconditional original rank, full-row,
or localized evaluation-kernel conclusion is recorded here.  The current
B4/B5 inputs remain genuine relations for the required rows and actual
ordinary modulo-square generation, or a genuine zero localized evaluation
kernel.  This note is not a counterexample inside K28 to those unresolved
properties: it is a counterexample to the proposed inequality-only inference.
