# K28 residue lower bound — exact arithmetic, not an exact class number

## Result and replay

For the actual totally real cubic already identified in the repository, write `D` for its field discriminant, `h` for its ordinary ideal class number, and `R` for its usual logarithmic regulator. Unconditionally,

```
60363 / 1000000 < residue(zeta_K, 1) < 5239885026954618 / 4398046511104
h * R > 8359481226833580452721141996018411736316317685308529820623623813764
```

The upper endpoint is the independent bounded comparison at `1b20774`. Run [replay.sh](<replay.sh>) for both endpoints and the class-number upper bound, or `python3 -B residue_lower_certificate.py` in this directory for only the lower endpoint. The [arithmetic checker](<residue_lower_certificate.py>) recomputes the census from the pinned field parameters. No relation files or GRH are used. This is not a Lean theorem and leaves `h` itself undetermined.

## Analytic certificate

Let `F = Q(sqrt(D))` and `M` be the `S_3` normal closure of `K`. They are totally real. The proved factorization in `proof/K28IndexCandidates.lean` has `D = 8` times an odd squarefree integer, so `disc(F)=D`. Artin factorization gives `zeta_M = zeta_F * L^2` with `L = zeta_K / zeta`, and the conductor-discriminant formula gives `disc(M)=D^3`. The ordinary class-number formula gives `L(1)=Res zeta_K=4hR/sqrt(D)>0`. The completed `L` is entire of order at most one (it is the completion of a nontrivial Hecke character over `F`), symmetric about `1/2`. Use

```
Lambda(s) = D^(s/2) pi^(-s) Gamma(s/2)^2 L(s)
Xi_M(s) = s(s-1) D_M^(s/2) pi^(-3s) Gamma(s/2)^6 zeta_M(s)
Xi_M = Xi_F Lambda^2.
```

Both entire functions are symmetric about `1/2`, with zeros in `0<=Re(s)<=1` by Euler product and symmetry. For a completed function `H` write `S_H(s) = sum_rho Re(1/(s-rho))` over zeros with multiplicity. For real `s>1` this is its logarithmic derivative: center the order-one Hadamard factorization and pair the zeros `a,-a`, whose genus-one exponentials cancel. The remaining linear exponential is constant by evenness; a central zero contributes its multiplicity divided by `s-1/2`. The paired series converges absolutely (each paired derivative is `O(1/|a|^2)`); so does the real-part series since `Re(rho)` is bounded. Each summand is nonnegative. For `1 < s <= 2`, the Euler product has `zeta_M'/zeta_M <= 0` and `psi(s/2) <= psi(1) = -EulerGamma < 0`. Thus

```
2 S_Lambda(s) <= S_XiM(s)
               = 1/s + 1/(s-1) + (3/2)ln D - 3 ln pi + 3 psi(s/2) + zeta_M'/zeta_M(s)
               < 1/(s-1) + c,  c=953/2,
```

using the exact `ln D < 317` comparison in the script. This upper bound is for the full sum, not a partial zero list.

There are no zeros of `Lambda` in the closed disk `|rho-1| <= r=1/2800`: take `d0=1/1150` and `s=1+d0`. If such a zero existed, `z=s-rho` belongs to the closed disk of radius `r` centered at `d0>r`. Inversion maps that disk into `Re(1/z) >= 1/(d0+r)` (directly, `(d0+r)Re(z) >= |z|^2`). Since each `Lambda` zero occurs at least twice in `Xi_M`, this would imply `S_XiM(s) >= 2/(d0+r) > 1/d0+c`, contradicting the preceding upper bound. In particular no assertion about a possible exceptional zero of the quadratic `zeta_F` is needed.

For `0<d<1` and `s in (1,1+d]`, compare summands at `s` and `s+d'` where `d'=1+d-s`. Write `z=s-rho`, `v=Re(z)/abs(z)` and `q=d'/abs(z)`. Then the ratio of the real parts of the inverses is `v(1+2vq+q^2)/(v+q) <= 1+q`: the difference after clearing the denominator is `q(1-v)(1+2v+q) >= 0`. Here `abs(z)>=abs(1-rho)>r` since `Re(rho)<=1`, so `S_Lambda(s) <= (1+d'/r) S_Lambda(1+d)`. The logarithmic derivative of the gamma/conductor factor of `Lambda` is greater than `154` on `[1,2]`. Indeed `ln D>316`, `ln pi<3/2`, and `psi(s/2)>=psi(1/2)=-EulerGamma-2ln 2>-(1+2*7/10)`. Integrate and pass to 1 from the right using positivity at 1:

```
log(L(1+d)/L(1)) < E(d) := (d+d^2/(2r))*(1/d+c)/2 - 154d.
```

For the main endpoint set `d=1/2000`, for which `E(d)=78041/80000`. The direct cross-check uses `d=1/1300`.

## Rigorous finite-prime arithmetic

At real `s>1`, put `x=p^(-s)`. The replay counts all primes through 65536 and reuses the certified maximal-basis splitting at the seven index primes; it also cross-checks the quadratic character against the Legendre symbol of `D` wherever unramified (2 is ramified). At the cutoff the cubic types are `111`, `21`, `3`, and `ram-21` (two deg-one primes, one ramified). By the Artin identity the respective local factors of `zeta_M` are `(1-x)^(-6)`, `(1-x^2)^(-3)`, `(1-x^3)^(-2)`, `(1-x)^(-3)`; they increase in `x`. Beyond the cutoff every `zeta_M` factor is at least one, so omitting them gives a true lower bound. Use `x >= (1-(7/10)bit_length(p)/b)/p` at `s=1+1/b`, by `exp(-y)>=1-y` and `ln 2<7/10`. This uses fractions, and the fixed-point cumulative product is rounded down.

For an upper bound on `zeta_F(1+1/2000)`, apply the same positive-real derivative argument to the entire completed real-quadratic character `L_F = zeta_F/zeta`, between `1+1/2000` and `u=1+1/160`. Its gamma/conductor factor is `D^(s/2) pi^(-s/2) Gamma(s/2)`. On this interval Gamma decreases and `pi>1`, hence

```
L_F(1+1/2000) <= D^(1/320) L_F(u) < (27/10) L_F(u).
```

At `u` the local ratio `L_F/zeta` is `1` for `chi_F=+1`, `(1-x)/(1+x)` for `chi_F=-1`, and `1-x` for `chi_F=0`. Every factor is at most 1, so omitting the tail only increases the product. Each is nonincreasing in `x`; substitute the rational lower `x` above and round cumulative products up. Multiply by `zeta(u)<161` and `zeta(1+1/2000)<2001`, both by integral comparison. Thus the replay proves

```
L(1)^2 > [certified finite zeta_M lower at 1+1/2000]
        / ([certified zeta_F upper there] * exp_upper(E(d))^2) .
```

The exponential upper is the degree-14 Taylor sum plus a geometric tail bound, using a uniform tail ratio `E(d)/16<1` after the next term. All bounds use integer/fraction comparisons, including the square-root floor and `isqrt(D)` when converting to `hR`. A separate cross-check does not use the quadratic comparison: for each cubic local factor of `L` the universal lower factor is the inert one `(1-x)/(1-x^3)`. The ratio over the inert value is nondecreasing in `x` and at least 1, so its finite product is a lower bound after factoring out `zeta(3s)/zeta(s) > 1/(1+b)` at `s=1+1/b`. Applying the same integrated zero estimate gives `L(1)>26765/1000000` on this independent Euler comparison route.

## Limits

The new lower endpoint and older upper endpoint differ by about a factor 20,000, nowhere near isolating an integer near even `h=2^20`. For example, obtaining `h<2^22` would imply `R>1.99e60` from the new product lower bound; this is not an unconditional regulator estimate in isolation. No fundamental units, unit index, or exact `h` are claimed. A practical exact approach would still need a rigorous unit or class-group calculation and a dramatically stronger analytic enclosure or another exact algebraic certificate. No old BNF was rerun.
