# Raw direct annihilation and integral ray injection

## Scope

Accepted direction A of `smx4zbdnr/m7`, bounded component 10. The full source
report is `RESULT.md`. This does not prove general nonsplit annihilation,
normalized (9), `DKSWDyadicUnits`, or ERH.

1. Signed coefficients give an explicit integral factor
   `inverseClassTheta = (1+c)A`, with no division by two. On any real
   group-ring module the corresponding class vanishes integrally in the
   minus quotient.
2. The integral map underlying the one-real-place injection is made explicit.
   Its injectivity follows from fixed-place injectivity, not flat base change.
3. Actual split coefficients and saturated physical layers supply the signed
   hypothesis. The raw full ray-minus class is then zero with identical
   $\mathbb Z_2$ and `Away(2)` tensor corollaries.

The word here is raw. DKSW's $\Theta/2^{n-1}$ is a different normalization;
this result does not justify cancelling scalars on class groups or evade the
general nonsplit Fitting/Ribet input.

## Verification

An independent reconstruction compiled byte-identical copies of the three
sources in dependency order using the pinned Lean 4.36 path. It exits 0 and
all 24 principal axiom reports have only the standard three. The terminal
receipt is:

```
M7_INDEPENDENT_REPLAY_OK: three modules; 24 standard-axiom declarations.
```

`Independent.replay.log` is the separate replay receipt. `replay.sh` is the
member's three-source rebuild and audit script with portable root discovery.
