# Direction D: scoped obstruction to the ramified-class shortcut

## Outcome

No `hg <= 13`, `dim W = 2`, `dimNormSel <= 29`, or Elkies rank upper bound is
proved here. The existing exact-small-presentation and transport hypotheses are
not discharged. No main-project file was changed and no new Lean declaration
was added.

Under those **existing conditional hypotheses**, write `V` for the actual
15-dimensional small-localized quotient and let
`W = span{rho_20650099,rho_P1,rho_P2}`. The independently checked derivative
relation gives `rho_1+rho_2+rho_3=0`, hence `g_S = 15-dim W` and `dim W <= 2`.
The following is then exact:

| `dim W` | `g_S` | existing `dimNormSel <= 16+g_S` |
|---:|---:|---:|
| 0 | 15 | 31 |
| 1 | 14 | 30 |
| 2 | 13 | 29 |

The proved lower rank/unit facts only imply `g_S >= 12`; they exclude none of
these rows. Consequently D's required improvement is exactly `dim W >= 2`, not
another matrix-rank calculation. Given the sum relation, that is equivalent to
**all three** `rho_i` being nonzero. Only the last row leaves the rank-one
Kummer-killing alternative available.

## A rigorous finite negative control

The decomposition `(p)=r^2 u` with `e=f=(2,1),(1,1)` does not, by itself,
force `r` to be nonzero in `Cl/2` or in any localization.

Let `K=Q(theta)`, `h(theta)=theta^3-2 theta-5=0`, `p=643`, and `r=157`. The
polynomial has discriminant `-643`, which is squarefree, so the power order is
maximal. Modulo 643,

```
h = (x-157)^2 (x-329),       h'(329) != 0.
```

Thus `R=(643,theta-157)` is the degree-one ramified prime and has norm 643.
For `alpha=2-3 theta^2`, exact arithmetic gives

```
alpha(157) = -73945 = -115*643,
Norm(alpha) = resultant(h,2-3*x^2) = -643.
```

Hence `alpha` belongs to `R`. Since `(alpha)` is contained in `R` and both
ideals have norm 643, `(alpha)=R`. Therefore this ramified prime is principal
and its class is zero modulo squares. This rules out a generic nonvanishing
proof based only on ramification, discriminant valuation, or local norm data;
it says nothing about the actual Elkies classes.

`verify_ramified_control.py` checks every integer/polynomial identity above
with SymPy, including irreducibility by the rational-root theorem. Independently,
the first section of `RamifiedClassObstruction.gp` checks the same principal
ideal by comparing its maximal-order HNF with that returned by
`idealprimedec`; it computes no `bnf` or class group.

## Bounded actual-field probe and its negative scope

For each of the three actual large Elkies primes,
`RamifiedClassObstruction.gp` uses only `nfinit`, `idealprimedec`, one default
`idealred`, ideal norms, and trial division through the old bound 1202639.
There is no `bnfinit`, relation search, class-group computation, matrix rank
run, or analytic computation.

* at 20650099 and P1, `idealred` returns the same ideal HNF;
* at P2, it returns a different, larger-norm representative, whose norm has
  the bounded factorization `2*3^2*C`, with the displayed large residual
  cofactor `C` (not asserted prime or composite).

Thus these three deterministic representatives provide no all-small-prime
class relation. This is a finite negative output about this probe only, not a
proof that the classes are principal, nonprincipal, zero, or nonzero.

## Exact new witness still needed

Let `rho_i` denote the images in the genuine small-localized `Cl/2`. A complete
D certificate must supply, for **each** `i`, a homomorphism `chi_i` on that
localized quotient with `chi_i(rho_i)=1`, or equivalent actual-presentation
vectors proving the same evaluations. An unramified quadratic extension of `K`
in which every small-localized prime splits completely and Frobenius at the
corresponding large ramified prime is nontrivial would provide such a witness
(with the appropriate archimedean convention). A ray character is useful only
after proving it descends through both localization and squares; nonvanishing
in a ray quotient alone is insufficient. Ordinary nonprincipality and the
necessary norm equation `N(a)=+-p` are also insufficient.

## Reproduction and verification boundary

From `.ultramath/smx480lwp/m1/`, run serially:

```sh
python3 verify_ramified_control.py > verify_ramified_control.log
/usr/bin/time -v gp -q -f RamifiedClassObstruction.gp \
  > RamifiedClassObstruction.log 2> RamifiedClassObstruction.time
```

Both completed successfully. The independent Python log ends
`CONTROL_ARITHMETIC_OK`; the GP log ends `IDEALRED_PROBE_DONE`. The final GP
receipt was also checked for syntax/runtime diagnostics after an initial
malformed-loop receipt was rejected; only the intentional PARI stack warning
remains.

There are no new `#print axioms` results because there are no new Lean proofs.
The finite computations are not presented as a Lean or final mathematical rank
certificate. `SHA256SUMS` records the final sources and receipts.
