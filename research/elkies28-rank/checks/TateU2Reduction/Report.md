# Tate–Kato route: an exact `U_2` reduction, not yet an Elkies evaluation

## Verdict

The four-symbol parity input can be reduced **exactly to two symbols**:

\[
B=[85/256]^+ + [77/256]^+ + [213/256]^+ + [205/256]^+
 =[85/128]^+ + [77/128]^+.
\]

This uses only `U_2 f=f` for the newform of Elkies28 (split multiplicative
reduction at 2, whose second **newform/L-series** coefficient is `a_2(f)=1`).
This coefficient is not the Weierstrass `x^2` coefficient, which is `-1`; the
independent sign certificate below checks both.  It preserves the existing Kato parity criterion and
introduces no GRH, ERH, BSD, class-group, or extra-axiom input.  It also improves
the feasible next computation: prove oddness of the reduced numerator of the
**two-value aggregate** in the same real-period normalization.  Neither of
those two Elkies values was computed, so this is not an algebraic rank upper
bound.  By itself the identity only removes a constant factor from the known
large-conductor algorithms.

## Exact lemma and proof

Let `f(z)=sum_{n>=1} a_n q^n`, `q=e^(2pi i z)`, and let `J_f(r)` be the
period integral `2pi i int_infinity^r f(z) dz` (with no real-period division).
Vertical integration gives

\[
J_f(r)=\sum_{n\ge1}\frac{a_n}{n}e^{2\pi i nr}.
\]

Averaging over the two dyadic additive twists kills exactly the odd Fourier
indices:

\[
\begin{aligned}
J_f(r)+J_f(r+1/2)
 &=2\sum_{2\mid n}\frac{a_n}{n}e^{2\pi i nr}\\
 &=\sum_{m\ge1}\frac{a_{2m}}m e^{2\pi i m(2r)}
 =J_{U_2f}(2r).
\end{aligned}
\]

Consequently, whenever `U_2 f=a_2 f`, taking real parts and dividing by the
same positive real period gives

\[
\boxed{[r]^+ + [r+1/2]^+ = a_2[2r]^+}. \tag{1}
\]

For a newform at a prime dividing its level, this is the usual `U_p` eigenvalue
relation; no good-reduction hypothesis is being made at 2.  On Elkies28,
`a_2=1`.  The cusp arithmetic is immediate:

* `213/256 = 85/256 + 1/2`, and doubling `85/256` gives `85/128`;
* `205/256 = 77/256 + 1/2`, and doubling `77/256` gives `77/128`.

Applying (1) to the first and third, and to the second and fourth terms of `B`,
proves the displayed two-symbol formula.  The identity is compatible with the
existing normalization because both sides use the same plus-symbol map for the
same curve model.

## Sign audit: Weierstrass `a_2` versus Hecke/newform `a_2`

There are two distinct `-1`/`+1` quantities in the target data.  The literal
Lean model in `LowerBoundLocal.lean`, lines 8–13, and the KSW curve equation
have Weierstrass `x^2` coefficient `a_2^W=-1`.  The original arXiv source
TeX (`1606.07178`, `ElkiesCurve-11.tex`, lines 137–141) was downloaded and
checked directly; its gzip source has SHA-256
`0b0e108d39b76ea70e5926d50d71600ae787e5940417a33fde8375014ae2e599`.
Equation (1), however, uses the
second coefficient of the modular newform.  Split multiplicative reduction has
L-series/Hecke value `+1`; PARI's official documentation explicitly assigns
`a_p=1` to split and `a_p=-1` to non-split multiplicative reduction:
<https://pari.math.u-bordeaux.fr/dochtml/html-stable/Elliptic_curves.html#ellap> .

The executable file `sign_audit.py` checks the literal target model directly.
Sage returns `E.a2()=-1`, `E.ap(2)=1`, and its newform expansion is

\[
q+q^2+q^4+q^5+q^7+O(q^8).
\]

Independent GP 2.17.3 output in `sign_audit_gp.log` gives `ellap(E,2)=1` and
`ellan(E,8)=[1,1,0,1,1,0,1,1]`, as well as split local reduction.  Hence the
Hecke eigenvalue in (1) is unambiguously `+1`, and the correct displayed
Elkies pair has **plus signs**.  Supplying minus signs by confusing it with
the Weierstrass coefficient would contradict the computed newform expansion.

For completeness, parity itself is sign-invariant: if a reduced rational
aggregate is `u/v`, then its negative is `-u/v`, with exactly the same numerator
oddness and 2-adic valuation.  Thus the odd-numerator/nonvanishing argument
is invariant under `B -> -B`; this observation does not alter the correct sign
in the $U_2$ identity.  The positive eigenvalue also confirms that the old
four-symbol convention using unit root `alpha=1` is internally consistent.

## Theorem scope checked at the primary source

Kazuya Kato, *p-adic Hodge theory and values of zeta functions of modular
forms*, Asterisque 295 (2004), Theorem 18.4, p. 281:
<https://www.numdam.org/item/AST_2004__295__117_0/> .
For an elliptic curve over `Q`, the stated bound is

* `rank E(Q) <= ord_(s=1) L_(p,alpha)` in the non-Tate case;
* `rank E(Q) <= ord_(s=1) L_(p,alpha)-1` in the Tate case.

There is no rank-zero/rank-one, BSD, GRH, or ERH hypothesis in that statement.
The same paragraph explicitly says that the exceptional-zero/Tate argument
will be given in `[KKT]` and outlines it below.  Thus my source check verifies
Kato's statement and its theorem-level interface, not a new independent proof
of that Euler-system input and certainly not a Lean formalization.  The local
text checked was `../../smx2y90cx/m3/sources/kato2004.txt`, lines 8704–8735,
SHA-256 `fb3d153f3d871914cf3c2663e0c0a634dbfafd0fc3bd0a8c8775a7ed71e69d4e`.

Using the already checked reduction `A_29 = B (mod 2 Z_(2))`, the new identity
also gives `A_29 = [85/128]^+ + [77/128]^+` modulo the same error.  That pair
is exactly the old `n=7` plus-symbol sum: the identity upgrades its error from
`O(1)` to `O(2)` by comparison with `n=8`, without adding any symbols.
Therefore the smallest remaining exact target is the reduced pair.  If the reduced
rational aggregate has odd numerator, the previously checked valuation argument
makes `A_29` nonzero; Kato's Tate subtraction then yields `rank<=28`.  An even
numerator is inconclusive, and no software timeout is evidence of zero.

## Tiny exact controls actually run

The script `u2_control.py` uses Sage 10.8.  Its complete output is in
`u2_control.log`; all assertions passed in about 1.8 seconds.

1. **Equation (1), exact eclib values.** Twelve cases on `14a1`, `26a1`,
   `34a1`, and `38a1`, with `r=1/8,3/16,85/256`, passed for both `a_2=-1`
   and `a_2=1`.
2. **The existing successful odd control, with only two inputs.** On `158a1`,
   the four values are `[2,-2,0,1]`; the reduced values are `[2,-1]`.  Both
   aggregates equal `1`.  Sage gives `A_29=1+O(2)`, and
   `v_2(A_29-1)=1`, so the reduced formula retains the successful parity test.
   On `346a1`, the four and two aggregates are both `-2`; on `142d1` and
   `26b1` they are both `0`.
3. **Independent implementation cross-check.** On `34a1`, all six cusp values
   (four denominator 256 and two denominator 128) agree exactly between the
   `eclib` and rigorously rounding `num` modular-symbol backends:
   the four values are `[-1,-1,1,1]`, the two values are `[0,0]`.
4. **A minimal normalization control.** On `11a1`, both backends return
   `[0]^+=1/5` and `[1/3]^+=-3/10`; independently,
   `L(E,1)/Omega_E^+` evaluates numerically to `0.200000000000000`.
5. **A direct target sign control.** `sign_audit.py` and
   `sign_audit_gp.log` distinguish Weierstrass `a_2^W=-1` from newform
   coefficient `a_2(f)=1`, with the exact target q-expansion reproduced above.

Reproduce the modular-symbol controls from this directory with:

```bash
python3 u2_control.py > u2_control.log 2>&1
python3 sign_audit.py > sign_audit.log 2>&1
```

No K28 `bnfinit`, full K28 modular-symbol construction, large matrix, GRH,
`native_decide`, `sorry`, opaque declaration, or upstream-MW proof was used.
These are ordinary exact mathematical computations, not a formal Lean proof.

## What this changes, and the precise remaining obstruction

Previously the finite certificate had four evaluations at denominator 256.
Now it has two at denominator 128, and the successful odd control was replayed
in precisely that reduced form.  This is a new, testable additive-twist/Hecke
formula rather than a relabeling of class generation.

The formula does **not** evaluate the remaining pair and does not furnish a
sub-`sqrt(N)` algorithm.  A continued-fraction or numerical integration method
still needs the target newform's periods/Fourier data with a rigorous
normalization and denominator certificate; lowering the denominator by two and
halving the number of evaluations does not overcome the 142-digit conductor.
Pollack–Stevens lifting still starts with the classical eigensymbol.  Therefore
the recommended next step is specifically an exact or rigorously rounded
**two-value aggregate** computation with an odd/even numerator certificate.
Until that input is supplied, this route remains open, not a claimed upper
bound.  The source-level check also leaves the large Kato/`[KKT]` formalization
outside the Lean target, exactly as before.
