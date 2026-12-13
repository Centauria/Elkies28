# Bounded norm-representative discovery (no theorem)

## Input and mathematical purpose

The exact integral residual ideal `R` in the preceding partial short-class
result has absolute norm shown here. If we found an explicit element `x ∈ R`
with `|N(x)|=N(R)`, and verified both conditions in the ordinary K28 maximal
order, then `span(x) ≤ R` and equal ideal norms would force `span(x)=R`. Thus
`(x)=R` would supply an ordinary retained-prime representative after the four
already separated factors. This is a sufficient condition, not an assertion
that such an `x` exists.

A directly norm-driven search need not produce such an element. Ideal/field
arithmetic must distinguish translated roots, basis denominators and signs;
ordinary K28 and normalized-factor objects must not be mixed.

## Tool and bounded attempt

The Wolfram evaluator session listed the actual symbols
`NumberFieldNormRepresentatives`, `NumberFieldIntegralBasis`,
`NumberFieldClassNumber` and `LatticeReduce`. Their existence is not proof that
a computation succeeded. There are no `*Ideal*` symbols returned by the same
symbol-name query, so an ideal factorization or class-value computed by a
third party must not be invented.

The following exact input was evaluated. The polynomial is the actual monic
field polynomial for `X` used in `K28IntegralTriple`, with theta=`k+c1*X`; it
does not use the normalized descent quotient as the ordinary number-field
object. `nr` is the exact norm of the integral residual `R` from `residual.json`.

```wolfram
cubA = -35676022072134269484503481261046298223875964999429256003;
cubC = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498;
nr = 741934510046105573509821347925098690503754815144901758384085026129920000;
thetaX = Root[Function[{x}, x^3 + cubA*x + cubC], 1];
normRepResult = MemoryConstrained[
  TimeConstrained[NumberFieldNormRepresentatives[thetaX, nr],
    20, "BOUNDED_TIME_ABORT"],
  700000000, "BOUNDED_MEMORY_ABORT"]
```

The actual evaluator return was `Out[2] = "BOUNDED_TIME_ABORT"`, with outer
API time constraint 30 seconds. No memory abort, candidate representative,
algebraic-norm claim, class number, unit list, or class-group generation fact
was returned. This computation consumed no candidate proof slot and gives no
unconditional class-group input. In particular it does not show nonprincipality
or nonmembership in the retained square-class image.

For an eventual candidate, exact `[1,theta,eta]` coordinates must be
reconstructed and its norm and membership in `R` must be independently checked
using `K28IntegralTriple.mul`/explicit tensor arithmetic, not accepted from
Wolfram. Even that would give only one ordinary-class representative, not
ordinaryPiModTwo surjectivity or the original rank-28 theorem.
