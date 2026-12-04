# Scoped verifier report (m6)

## Outcome

I did not prove `g_S<=13` or the final rank equality. I obtained (1) a new exact closed norm-square counterexample that isolates why a valuation kill cannot follow from the two NormSel defining conditions, and (2) a rational-representative ramified valuation lemma that does give an all-point kill in the actual normalized coordinates. Independently, the board's real-sign functional is a simpler valid route to the same point-kill; its Lean integration belongs to m3/m4 and is not claimed here.

I also independently imported the public checkpoint, printed its literal target statements, and rechecked the standard axiom sets.

## 1. Exact closed norm-square counterexample (all asserts replayed)

Let `K=Q(theta)`, `theta^3-2 theta-5=0`, `p=643`. Then `disc(h)=-p` and

`h mod p = (X-157)^2 (X-329)`.

Write `w,u` for the primes at the repeated and simple roots, so
`(e_w,e_u)=(2,1)` and `(f_w,f_u)=(1,1)`. Define

```
g3 = 2-3 theta^2,  g4 = 8-3 theta^2,
alpha = g3*g4 = 16+45 theta-12 theta^2.
```

Exact resultants give `N(g3)=N(g4)=-643` and
`N(alpha)=413449=643^2`. Evaluations at `(r,s)=(157,329)` are

```
g3(r)=-115p,         g3(s)=-505p-6,
g4(r)=-115p+6,       g4(s)=-505p.
```

Both factors are integral and their norms have support only at p. Since both
residue degrees are one, their two valuations are nonnegative and sum to one.
The residues therefore force respectively `(v_w,v_u)=(1,0)` and `(0,1)`.
Hence `alpha` has valuations `(1,1)`. Moreover alpha is integral with norm
supported only at p, so **every valuation outside p is zero**. In particular,
for `S` equal to all primes above `{2,643}`, alpha is closed away from S, has
exact square norm, and is a nonzero square class (its two valuations at p are
odd). The single ramified valuation is nonzero on it.

This is a direct certificate, not a PARI class-number assertion: no GRH, unit
search, analytic input, or class-group calculation is used. Replay:

```
python3 verify_closed_counterexample.py
```

The captured output ends `ALL EXACT ASSERTIONS PASSED`; see
`verify_closed_counterexample.log`. Script SHA-256
`335cb1bbccc3901551e74591d8ee7bd24b3be635e87a9822ce2a2945ad4ac62a`,
log SHA-256 `872519f4befb236397f922a558401fffaeb06b1c82508971ba6513710a64c0c8`.

**Scope:** this does not exhibit an elliptic point outside every proposed
point-killing kernel. It proves that closedness plus square norm, without the
special `x-root` shape or real/local elliptic data, cannot prove such a kill.

## 2. Special rational-representative ramified lemma

At a tame two-prime fibre with data `(e,f)=((2,1),(1,1))`, suppose
`v_w(theta-r)=1`, `v_u(theta-r)=0`. For rational `t`, put
`gamma=theta-t=(theta-r)-(t-r)` and `k=v_p(t-r)`.

* `k<0` gives `v_w(gamma)=2k`; `k=0` gives valuation zero.
* `k>=1` gives `v_w(gamma)=1` and `v_u(gamma)=0`, hence
  `v_p(N(gamma))=1` since both residue degrees are one and there are no more
  primes above p.

Thus, **whenever `v_p(N(gamma))` is even, `v_w(gamma)` is even**. Arbitrary
closed norm-square elements do not have this property, as section 1 shows; the
rational scalar `t-r` is essential.

For the actual normalized Elkies coordinates, write `beta=root(h)` and
`a=(1-3 beta)/4`. For rational normalized `x`, put `t=(1-4x)/3`. The checked
`K28NormalBridge` substitutions yield

```
x-a = (3/4)*(beta-t),
cubicX(x) = -(27/64)*h(t),
cubicX'(a) = (9/16)*h'(beta).
```

At `p=20650099` all displayed scalars are p-units. For a curve point,
`cubicX(x)=y^2`, so the norm valuation is even and the lemma gives even
ramified valuation of every actual affine representative; infinity is
immediate. `BigPrimeKummer` supplies the needed repeated/simple ideal data.
This is an alternative all-point valuation kill once the prime is transported
along the actual `cubicX_algEquiv_K`.

For nonvanishing, do not confuse raw and normalized derivatives. The latter is
`d'/N(d')`. In this fibre the raw derivative valuations are `(1,0)`, hence
`v_p(N(d'))=1` and the normalized derivative has ramified valuation `1-2=-1`.
This is odd, so it is a valid nonzero witness modulo squares. The existing
`GlobalNormWitness.factorValuation_ne_zero` assumes valuation exactly `+1` and
therefore needs an odd-valuation variant or inversion; it does not literally
apply at `-1`. The full audit is `ramified_kummer_audit.md`.

The real-sign kill independently found by m5/m4 avoids this ramified adapter:
for ordered real roots `r1<r2<r3`, the sign of `sigma2(z)*sigma3(z)` kills every
point image and is negative on the normalized derivative. I checked that
algebraic argument but did not compile their unfinished source.

## 3. Public checkpoint replay

HEAD and both checkpoint sources were unchanged:

```
3797092abca6b24d94c983a2501a193f95b5c8c0
PrimeAbove26.lean          a62f94202a404782e9dca549f4a6287f213fedd8093d24b2577571fc371b18d9
BadPrimeFibreProgress.lean b6eeae4bacc5a6c97b7c40d2e9ae14028bb74f4552deec69c01dc802ab9f9c92
```

`CheckpointAudit.lean` imported the preserved oleans serially and printed the
literal statements: `FactorPrimesAbove.ncard=26`, `dimNormSel<=16+g_S`,
`12<=g_S`, and the conditional original equality assuming `g_S<=12`. Lean
exited 0 in 2.46 seconds (6.79 GB max RSS). Every printed axiom list is exactly
`[propext, Classical.choice, Quot.sound]`; see `CheckpointAudit.log` (SHA-256
`ed6fdc343368a213c8621b76fc43df7b1f6a24b98a055583f441748996328fa6`).
No hidden GRH/BSD premise or target-domain substitution was found.

## Remaining exact premises

The actual global upper-bound route still needs an unconditional genuine
localized `g_S<=13` (or a different numerical dimension bound), even with the
point-killing functional. This report supplies no such class bound and does
not claim an unconditional rank theorem.
