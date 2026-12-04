# Controlled aggregation of the twelve actual bad-prime fibres

**Status: independently rebuilt arithmetic/fibration component.  This fills the
shape and transport of the 26-place computation, not its eleven remaining
numeric certificates or any final rank theorem.**

## Exhaustion of the literal base-set

`badPrimesEquivList` uses Rat.HeightOneSpectrum.primesEquiv and the already
verified badPrimeList/natGenerator disjointness to prove that the normalized
`badPrimes (𝓞 ℚ)` is equivalent to the genuine twelve-element rational-prime
subtype:

```
2, 3, 5, 7, 11, 13, 17, 19, 48463, 20650099, P1, P2.
```

Via `Fintype.sum_equiv` and `List.sum_toFinset` (with the established no-duplicate
list), every literal under-fibre sum expands into exactly twelve terms, once
each, with their actual FactorIntegers types.  Thus pairwise exhaustion and
duplicates are accounted for inside Lean, not in the projection report.

## The proved p=3 endpoint and uniform K28 transport

`badPlace_three_eq_v3bad` shows that the list's p=3 is the raw place used by
`PrimeThreeLiteral`: apply_symm_apply identifies it with the prime-labelled 3,
and the existing natGenerator_v3 certificate yields agreement via subtype.ext.
Therefore `fibreCard_badPlace_three` inserts the already proved physical
under-fibre cardinal 3.

For any listed rational prime p, `fibreCard_badPlace_eq_K28_span` relates that
literal under-fibre to the ordinary K28 ideals above `(p : ℤ)`.  The transport
uses actual ideal maps with base-int/rational-integer compatibility, the
`factorPrimesOverEquiv_K28` branch of the real ring equivalence, and the proved
`card_underFiber_eq_K28_span_natGenerator` / `natGenerator_badPlace` connectors.
It is not a simplifying assertion that arbitrary height-one spectrums share a
base under the same name.

## What the two completion theorems really say

`sum_fibreCard_eq_26_of_K28_remaining_eleven` states that splitting certificates

```
Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)) =
  (3 at p=3 and 2 otherwise for the remaining entries)
```

at

```
2, 5, 7, 11, 13, 17, 19, 48463, 20650099, P1, P2
```

imply total 26.

`ncard_primesAbove_eq_26_of_K28_remaining_eleven` transports that sum through
`UnitSquares.ncard_primesAbove_eq_sum_fibres`, giving the actual
`FactorPrimesAbove ... .ncard = 26`.  The other remaining `hg ≤ 12` on the
localized T.integer group is untouched.  The source does not manufacture any
of those eleven certificates, an unconditional T.ncard or OMA.solution, GRH,
class rank, or Selmer statement.  Its scope is exactly the controlled
aggregation/transport plus the already verified p=3 endpoint.

## Verification

Independent compilation completed in 3.68s with the expected source SHA
`865ba91eec0948eb5859c24fe83cdf32ae4d0321167c355a6bd937da51a9cfed`.
All nine main axiom reports use only `propext`, `Classical.choice`, `Quot.sound`.
The final log sources are free of sorryAx and Lean errors.  Source/olean/log/ilean
and all dependency hashes pass.

Inputs remaining, in required type:
`Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)) = k`,
for p=2 (k=2), p=5 (k=3), and p=7,11,13,17,19,48463,20650099,P1,P2 (k=2).
These are not statements supplied by frozen GP output; they are goals.
