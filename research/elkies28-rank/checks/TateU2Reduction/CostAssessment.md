# Cost of the two-symbol Tate target

Computed with the unchanged, previously verified 142-digit conductor `N` and
`Q = N/2`, of height-optimized Wuthrich numerical integration:

        scale(m) = m sqrt(Q)/(2*pi)
        T(y,1)   = scale(m) * log(scale(m)).

At `eps=1` this is a lower scale for rigorous choices `eps <= 1`, not an exact
benchmark. See Wuthrich, *Numerical modular symbols for elliptic curves*,
arXiv:1608.06423, and the older audited `modular_symbol_cost.py`.

Results (Decimal precision 80):

- `m=256`: `T(y,1)≈2.8166509521e74`;
- `m=128`: `T(y,1)≈1.4024559590e74`;
- ratio `m128/m256=0.4979161361749006366`.

Crucially, four symbols to two symbols does not yield a sub-`sqrt(N)` method.
Batch evaluation or sharing could alter implementation constants, but not the
main mathematical exponent. Therefore no full Elkies two-value computation was
launched after this estimate.

An exact rational numerator/bracket or exact 2-adic value is required. Merely
seeing zero or a tiny nonzero value in floating arithmetic does not certify odd
numerator, nor does replacing it with a guessed rational reconstruction.
Further evaluation is reasonable only if an alternative lower-complexity
algorithm or normalization is identified. Sage/Pollack--Stevens uses the
underlying classical modular-symbol backend and does not supply such a bypass.
