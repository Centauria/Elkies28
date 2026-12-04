# Ramified Kummer audit: closed-group counterexample and point-representative lemma

## 1. A closed norm-square class with odd ramified valuation

Let `h(T)=T^3-2T-5`, `K=Q(theta)`, and let `S` consist of every prime above
`2` and `643`. The discriminant is `-643`; modulo 643,

`h(T) = (T-157)^2 (T-329)`.

PARI/GP `bnfcertify=1` gives the S-unit generators
`g1=x+1`, `g2=2`, `g3=2-3 theta^2`, `g4=8-3 theta^2`, together with the
ordinary unit `theta-2` and `-1`. In the ordering of
`concat(idealprimedec(N,2),idealprimedec(N,643))`, their valuation vectors are

```
g1: (2,0,0,0),  N(g1)=4
g2: (1,1,0,0),  N(g2)=8
g3: (0,0,1,0),  N(g3)=-643
g4: (0,0,0,1),  N(g4)=-643.
```

Consequently

`alpha = g3*g4 = 16 + 45 theta - 12 theta^2`

is an S-unit, `N(alpha)=643^2` is an exact square, and its valuations at the
ramified and simple primes above 643 are respectively `1,1`. In particular its
mod-square class is nonzero and the single ramified valuation is nonzero on it.
Thus **closedness away from S plus square norm alone cannot prove that the
ramified valuation kills the whole norm-restricted group**. Any kill must use
the special shape `x-root` of elliptic Kummer representatives (or other local
elliptic information).

The class/unit computation is not needed for this conclusion. Directly,
resultants give `N(g3)=N(g4)=-643`. Both factors are integral, and their
residues at `(r,u)=(157,329)` are respectively `(0,637)` and `(6,0)` modulo 643.
Residue degrees one and the norm bounds therefore force their valuation vectors
to be `(1,0)` and `(0,1)`. Since alpha is integral with norm `643^2`, every
valuation outside 643 (in particular outside S) is zero automatically.

Receipts: `verify_closed_counterexample.py` reruns these direct assertions with
SymPy (all passed), with output `verify_closed_counterexample.log` and hashes in
`counterexample_hashes.sha256`. The earlier independent PARI cross-check is in
`sunit_control.gp/.log` and `normsel_control.gp/.log`. This is an exact
small-field control, not an assertion about the K28 class group.

## 2. The special representative lemma at a tame `(e,f)=((2,1),(1,1))` fibre

Let `theta` generate a cubic field and suppose that above an odd rational prime
`p` there are exactly two primes `w,u`, with

```
e_w=2, f_w=1;  e_u=1, f_u=1;
v_w(theta-r)=1, v_u(theta-r)=0
```

for a rational integer `r` reducing to the repeated root. Let `t` be rational
and put `gamma=theta-t=(theta-r)-(t-r)`, `k=v_p(t-r)`.

* If `k<0`, then `v_w(gamma)=2k`, which is even.
* If `k=0`, then `v_w(gamma)=0`.
* If `k>=1`, then `v_w(t-r)>=2`, so `v_w(gamma)=1`; also `v_u(t-r)>=1`,
  hence `v_u(gamma)=0`. Since both residue degrees are one and there are no
  further primes above `p`, this gives `v_p(N(gamma))=1`.

Therefore, **if `v_p(N(gamma))` is even, `v_w(gamma)` is even**. This argument
uses the special scalar `t-r`; it is false for arbitrary closed norm-square
classes, as section 1 shows. No denominator-square assumption on a point's
`x`-coordinate is needed.

## 3. Application to the actual normalized Elkies28 coordinates

Let `beta=root(h)` in K28 and `alpha_root=(1-3 beta)/4` be the root of the
actual normalized curve cubic `cubicX`. For a rational normalized `x`, set
`t=(1-4x)/3`. Then

```
x-alpha_root = (3/4)*(beta-t),
cubicX(x) = -(27/64)*h(t),
cubicX'(alpha_root) = (9/16)*h'(beta).
```

These are precisely the checked substitutions in `K28NormalBridge.lean` (the
derivative identity follows by differentiation), not a substitution of an
arbitrary isomorphic root.

At `p=20650099`, `3/4`, `27/64`, and `9/16` are all p-adic units.
`BigPrimeKummer.lean` proves the fibre shape and `v_w(beta-r)=1`; the remaining
easy ideal fact `v_u(beta-r)=0` follows because the two modular roots are
distinct. For an actual elliptic point, `cubicX(x)=y^2`, so its p-adic
valuation is even. The formula above then says `v_p(N(beta-t))` differs from
it by the valuation of the p-unit `-27/64`, hence is even. Section 2 gives

`v_w((3/4)*(beta-t)) = v_w(beta-t) = even`.

Transporting `w` along the *actual* `cubicX_algEquiv_K`, the on-S valuation
functional therefore vanishes on every affine Kummer representative (and on
the point at infinity).

For nonvanishing one must account for the normalization in
`GlobalNormWitness.normalizedDeriv`: it is `f'(alpha)/N(f'(alpha))`, not just
`f'(alpha)`. The raw derivative has `w`-valuation 1 by `BigPrimeKummer` and the
p-unit scalar `9/16`. Also `v_u(f'(alpha))=0`, so `v_p(N(f'(alpha)))=1`; the
rational denominator consequently has `w`-valuation 2. Thus the normalized
derivative has exact `w`-valuation `1-2=-1`, which is odd. Its mod-two square
class is therefore a genuine nonzero witness. The existing Lean lemma
`factorValuation_ne_zero` assumes valuation exactly `+1`, so it does **not**
literally apply at `-1`: a small odd-valuation variant (or inversion in the
square class) is still required. Subject to that adapter, this is a complete
mathematical route to the requested nonzero `phi` killing every actual point,
once `g_S<=13` is supplied by the class-group route.

This note does **not** prove `g_S<=13`, nor does it claim the valuation
functional kills arbitrary NormSel classes. Section 1 explicitly disproves the
latter as a general consequence of the two defining conditions.

## 4. Numerical sanity check only

`point_valuation_control.gp` evaluated the first sixty multiples of `(3,4)` on
`y^2=x^3-2x-5`; all ramified valuations were zero modulo two and the norm was
exactly `y^2`. This finite check is not used in the proof above.
