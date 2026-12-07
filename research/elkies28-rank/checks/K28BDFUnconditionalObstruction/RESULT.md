# Direction C: exact negative certificate for unconditional BDF Corollary 5.2

## Outcome and scope

The proposed unconditional BDF substitution **does not apply to K28 at the
retained cutoff `200440`**. More strongly, the literal Corollary 5.2 numerical
hypothesis is false for the actual K28 field at every integer cutoff
`1 < T ≤ 2^34 = 17,179,869,184`.

This is a certified negative analytic result. It is **not** a proof that small
prime ideals fail to generate, and it is **not** an ordinary generation or
integral-kernel result. Ordinary `twoSpan` generation for the literal
`K28OrdinaryPresentation.ordinaryPrime` / `ordinaryPi` family remains open, as
does the exact integral row kernel. Cutoffs above `2^34` were not decided here.
The more general Theorem 5.1 with an arbitrary admissible test function is not
claimed to be excluded.

## Source argument checked

The retained `OnBach.pdf`, pp. 10–12, drops GRH before Theorem 5.1. For
`F(x) = f(x)/cosh(x/2)`, the transform satisfies

```text
Re Φ(1 + it) = FourierCosine(f)(t) ≥ 0.
```

The maximum principle and `Φ(s) = Φ(1-s)` then give nonnegativity throughout
the critical strip, so the nonprincipal zero sum can be dropped without the
critical-line argument from section 2. This is a genuinely different analytic
route. For the tent `f(x) = 1 - x/log T` on `[0,log T]`, Corollary 5.2 uses

```text
h₁ = π²/4,     h₂ = log 4,
S(T) = P(T) - (n*h₁ + r₁*h₂)/log T,
P(T) = 4 * Σ_{n<T} Λ_K(n) * (1 - log n/log T)/(1+n),
D(K) = log |disc K| - n*(γ + log(4π)) - r₁.
```

Here `Λ_K` is the actual grouped ideal von Mangoldt weight `New.vonMangoldtK`;
the sum contains all prime-ideal powers. Corollary 5.2 requires `S(T) > D(K)`.
The `4/(1+n)` weight must not be confused with the RH criterion's `2/sqrt n`.

The Lean definitions in `src/K28BDFUnconditionalObstruction.lean` are exactly
these formulas, specialized through the actual maximal-order discriminant and
three-real-place certified identity. They are marked `@[irreducible]` solely to
stop elaboration from reducing `Finset.range 200440`; every semantic proof uses
explicit `unfold` or `rw`.

## Kernel-checked elementary obstruction

The retained CFT source proves, with standard axioms only,

```text
New.vonMangoldtK_le_finrank_mul_vonMangoldt :
  Λ_K(n) ≤ [K:Q] * Λ(n),

New.sum_vonMangoldt_div_le :
  Σ_{n ∈ Ioc 0 T} Λ(n)/n ≤ log T + 1.
```

For `n<T`, the tent is at most 1, and `1/(1+n) ≤ 1/n` for positive `n`.
Consequently, without any splitting computation,

```text
P(T) ≤ 4*[K:Q]*(log T + 1).
```

The archimedean correction is nonnegative, so the same bound holds for `S(T)`.
For K28 the left factor is 12. The source separately proves `D(K28) > 300`
using the actual field discriminant, logarithm bounds, `γ < 2/3`, and the
three-real-place theorem. If `T ≤ 2^34`, then

```text
S(T) ≤ 12*(34*log 2 + 1) < 294.805 < 300 < D(K28).
```

Thus `S(T) > D(K28)` is false. In particular, `200440 ≤ 2^34` gives the literal
failure in `src/Audit.lean`.

The seven main declarations' raw `#print axioms` reports contain only
`propext`, `Classical.choice`, and `Quot.sound`. No GRH/ERH, zero-free region,
class number, class generation, row exactness, or numerical axiom is supplied.

## Independent numerical comparison (supporting evidence only)

`work/bdf_unconditional_audit.py` reuses the exact modular splitting enumeration
from the independently reviewed RH audit but replaces the weight and constants
with Corollary 5.2. The 200-bit interval run has 18,300 summands and reports

```text
P(200440)       = 28.87036903860188325378188622966902...
A/log T         = 0.94698807998567073476608249471033...
S(200440)       = 27.92338095861621251901580373495868...
D(K28)          = 304.25065189282729317902801892055997...
S(200440) - D   = -276.32727093421108066001221518560128...
```

Every interval's relevant upper/lower endpoint confirms the sign. The
coarser, kernel-checked upper bound is `12*(log T + 1) = 158.499242748...`,
also below `D`. The numerical enumeration is supporting evidence, not a Lean
input; the compiled proof does not depend on it.

## Exact remainder

This closes the proposed use of **Corollary 5.2 at all cutoffs through `2^34`**,
not the class-group problem. No theorem here identifies the retained prime
coverage, forms the ordinary `twoSpan`, evaluates the full prime sum in Lean,
produces an ordinary class number, saturates the row lattice, or computes its
integral kernel. A future unconditional analytic route needs either a cutoff
above the certified exclusion and a new finite certificate, or a genuinely
different generation theorem.
