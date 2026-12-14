# Independent mathematical audit of Route E2 and the proposed `708` bound

Date: 2026-12-14. Initial scope: independent mathematics only; no Lean edits
and no builds. Section 9 records the subsequent, separately compiled Lean
assembly on 2026-12-15.

## Executive verdict

The final inequality

\[
\boxed{\sqrt T<708}
\]

**does survive**, assuming ERH for the relevant Dedekind zeta functions and the
standard completed-xi/Hadamard theory. The subsequent algebra, Dirichlet tail,
Phragmen--Lindelöf (PL) step, and limit \(b\downarrow1/2\) can all be made
rigorous.

There are, however, important qualifications.

1. **The proposed finite-truncation proof in E2.2 does not prove its claimed
   \(O(R^{-1/2})\) remainder bound.** From the stated
   \(\exp(O(|z|^{3/2}))\) growth, the direct Borel--Carathéodory/Cauchy scaling
   gives only \(O(R^{1/2})\) for a logarithmic derivative on a fixed compact
   set. That is insufficient to take the proposed limit. A global even,
   order-at-most-one Hadamard argument, or an equivalent vanishing-remainder
   theorem, repairs this step.
2. **The numerical cutoff is \(T<501264=708^2\), not \(T<708\).** If `708` is
   being used as a prime-norm cutoff, that interpretation is not supported by
   this argument.
3. The Dirichlet tail must be written with the extra fixed factor \(T^2\), for
   example
   \[
   |Q(\sigma)|\le \frac{2q_K(2)T^2}{a^2}T^{-\sigma},
   \qquad \sigma\ge2.
   \]
   This is precisely strong enough for the weighted real-axis hypothesis in PL.

No contradiction was found in the three-point coefficients, the archimedean
constants, the Cayley bound, or the final integer arithmetic. Literal equality
of \((1/a+2/a^2)(a+S(1)/2)^2\) with `708` would be false when \(S(1)<350\);
the correct statement is strict inequality, with equality only after replacing
\(S(1)\) by the upper bound `350`.

## 1. Standing notation and inputs

Let \(K\) be totally real cubic, let \(H/K\) be a totally real unramified
quadratic extension, and let \(\chi\) be its nontrivial quadratic character.
Then

\[
[H:\mathbf Q]=6,\qquad |D_H|=|D_K|^2,\qquad
\zeta_H=\zeta_KL(\cdot,\chi).
\]

Put

\[
\Gamma_R(s)=\pi^{-s/2}\Gamma(s/2),\qquad
g(s)=\frac{\Gamma_R'}{\Gamma_R}(s)
=-\frac12\log\pi+\frac12\psi(s/2),
\]
\[
P_0(s)=\frac1s+\frac1{s-1},\qquad
q_F=-\frac{\zeta_F'}{\zeta_F},\qquad
q_\chi=-\frac{L'}L(\cdot,\chi).
\]

The completed xi is

\[
\xi_F(s)=s(s-1)|D_F|^{s/2}\Gamma_R(s)^{[F:\mathbf Q]}\zeta_F(s),
\]

and

\[
X=\frac{\xi_K'}{\xi_K},\qquad
Y=\frac{\xi_H'}{\xi_H}-\frac{\xi_K'}{\xi_K},\qquad
S=X+Y=\frac{\xi_H'}{\xi_H}.
\]

For the explicit K28 cubic, the value of `K28Cubic.Dfield` gives

\[
\log|D_K|=316.575371628439764\ldots<317.
\]

For example, the exact decimal estimate \(D_K<4\,10^{137}\), together with
elementary bounds for \(\log4\) and \(\log10\), certifies the last inequality.

## 2. E2.1: completed xi, zero multiplicities, and positivity

### 2.1 The points \(s=0,1\)

Before multiplication by \(s(s-1)\), the completed Dedekind zeta has simple
poles at \(s=0,1\). Gamma poles cancel the trivial zeta zeros in the usual
completed functional equation. Multiplication by \(s(s-1)\) clears these two
remaining poles, and

\[
\xi_F(0)=\xi_F(1)\ne0.
\]

Thus it is incorrect to describe \(\xi_F\) as having zeros at \(0,1\). In
particular, \(X\) and \(Y\) are finite at \(s=1\).

Under ERH, all zeros of \(\xi_F\) lie on \(\Re s=1/2\): there are no zeros for
\(\Re s>1\), functional-equation reflection excludes \(\Re s<0\), and the
archimedean factors have canceled the trivial zeros. A zero at \(s=1/2\) is
allowed. For

\[
E_F(z)=\xi_F(1/2+z),
\]

the functional equation makes \(E_F\) even, so a central zero has even order
\(k=2m\).

### 2.2 The quotient for \(Y\)

The archimedean and discriminant factors give the exact identity

\[
\frac{\xi_H(s)}{\xi_K(s)}
=|D_K|^{s/2}\Gamma_R(s)^3L(s,\chi).
\]

Since \(\chi\) is nontrivial, its completed \(L\)-function is entire. Hence the
quotient is entire, and every zero of \(\xi_K\) occurs in \(\xi_H\) with at
least the same multiplicity, including the central zero. Equivalently, the
zero multiset of the quotient is the zero multiset of the completed
\(L_\chi\).

### 2.3 Clean zero-sum repair

Apply the following standard result to \(E_K,E_H\), and to the centered
quotient \(E_H/E_K\): an even entire function of order at most one, with zeros
only on the imaginary axis, has the locally uniform product representation

\[
E(z)=Cz^{2m}\prod_{\gamma>0}
 \left(1+\frac{z^2}{\gamma^2}\right)^{m_\gamma}.
\]

There is no factor \(e^{bz}\), by evenness, and no factor \(e^{cz^2}\), since
that would have order two. Therefore

\[
\frac{E'}E(z)=\frac{2m}{z}
 +\sum_{\gamma>0}\frac{2m_\gamma z}{z^2+\gamma^2}.
\]

Writing \(z=s-1/2\) and \(x=\Re z>0\), each term satisfies

\[
\Re\frac{2z}{z^2+\gamma^2}
=\frac{x}{|z-i\gamma|^2}+\frac{x}{|z+i\gamma|^2}>0,
\qquad
\Re\frac{2m}{z}=\frac{2mx}{|z|^2}\ge0.
\]

This proves

\[
\boxed{\Re X(s)\ge0,\qquad \Re Y(s)\ge0\qquad(\Re s>1/2).}
\]

They are real and nonnegative at real \(s>1/2\). Applying the argument directly
to \(E_H/E_K\) is cleaner than subtracting two separately regularized zero
lists.

## 3. E2.2: finite truncation and Borel--Carathéodory

### 3.1 What is correct in the prompt

The bound

\[
E_F(z)=\exp(O(|z|^{3/2}))
\]

is valid, although weaker than the standard order-one statement. The existing
order-one growth interface with exponent \(1+\varepsilon\), at
\(\varepsilon=1/2\), gives this after a harmless translation.

A precise version of the intended truncation is as follows. Let \(k=2m\) be
the central zero order and set

\[
\widetilde E_F(z)=z^{-k}E_F(z),
\]
\[
H_R(z)=
\frac{\widetilde E_F(z)}
 {\displaystyle\prod_{0<\gamma\le R}
  (1+z^2/\gamma^2)^{m_\gamma}}.
\]

Then \(H_R\) is even, \(H_R(0)=\widetilde E_F(0)\ne0\) independently of \(R\),
and \(H_R\) is zero-free on \(|z|<R\). One may divide by the constant
\(H_R(0)\) to normalize the logarithm at zero.

For \(0<\gamma\le R\) and \(|z|=2R\), reverse triangle indeed gives

\[
\left|1+\frac{z^2}{\gamma^2}\right|
\ge \frac{|z|^2}{\gamma^2}-1
=\frac{4R^2}{\gamma^2}-1\ge3.
\]

Consequently, on this circle,

\[
|H_R(z)|\le |\widetilde E_F(z)|
\]

(and there is an even stronger factor \(3^{-N(R)}\)). The maximum modulus
principle then supplies an \(\exp(O(R^{3/2}))\) upper bound inside the circle.
These parts of the proposed setup are sound, but the prompt omitted precisely
the central-zero normalization, \(H_R(0)\), and the zero-counting statement.

### 3.2 The claimed derivative decay does not follow

On a fixed compact set, Borel--Carathéodory followed by Cauchy has the scaling

\[
\sup \Re\log|H_R|=O(R^{3/2})
\quad\Longrightarrow\quad
\frac{H_R'}{H_R}=O\!\left(\frac{R^{3/2}}R\right)
=O(R^{1/2}),
\]

not \(O(R^{-1/2})\). Evenness and the constant normalization of \(H_R(0)\) do
not improve this general Cauchy scaling. The proposed
\(O(R^{-1/2})\) assertion is therefore **unproved by the stated argument**.
The growing bound \(O(R^{1/2})\) cannot be inserted into a limit to discard
the remainder.

This criticism concerns the derivation, not a claim that the logarithmic
derivative of this particular xi quotient cannot decay. A correct proof of
decay needs additional zero-product information.

### 3.3 Zero counting and what it actually gives

Jensen's formula and the displayed growth yield

\[
N(R):=\sum_{0<\gamma\le R}m_\gamma=O(R^{3/2}).
\]

Integration by parts then gives

\[
\sum_{\gamma>R}\frac{m_\gamma}{\gamma^2}=O(R^{-1/2}),
\qquad
\sum_{\gamma>0}\frac{m_\gamma}{\gamma^2}<\infty.
\]

At a fixed \(z\), the tail of the **canonical zero sum** consequently has an
\(O_z(R^{-1/2})\) estimate. But to identify \(H_R'/H_R\) with that tail, one
must exclude an additional exponential factor. Doing so is essentially the
global Hadamard identification that the prompt hoped to avoid. Zero counting
alone does not repair the stated Borel--Carathéodory deduction.

For later use, either of the following is sufficient:

- the full locally uniform zero-product formula in Section 2.3; or
- a common sequence \(R_j\to\infty\) for which the remainder tends to zero at
  every point being considered.

For positivity at one fixed \(s\), a sequence tending to zero at that single
point is enough. For the three-point inequality, one needs a common sequence
at the three points \(s=1,11/10,3/2\). The bare estimate \(O(R^{1/2})\) gives
neither statement.

For \(Y\), using the same truncation radius for \(K,H\) still leaves the
difference of the two remainders. If both remainders vanish, their difference
vanishes; finite zero multiplicities subtract nonnegatively. Alternatively,
apply the argument directly to \(\xi_H/\xi_K\), which avoids this issue.

### 3.4 The exact three-point repair

The global zero sum gives, for \(u>0\),

\[
f(u):=\sqrt u\,S(1/2+\sqrt u)
=2m+\sum_{\gamma>0}2m_\gamma\frac{u}{u+\gamma^2}.
\]

Since

\[
\frac{d^2}{du^2}\frac{u}{u+c}=-\frac{2c}{(u+c)^3}\le0,
\]

\(f\) is concave. No separate \(s(s-1)\), discriminant, or gamma contribution
has been dropped: those factors are already encoded in the completed-xi zero
product.

A general concavity API is unnecessary. For \(c\ge0\) and
\(h_c(u)=u/(u+c)\), the exact rational identity is

\[
\boxed{
 h_c(9/25)-\frac{64}{75}h_c(1/4)-\frac{11}{75}h_c(1)
 =\frac{176c}{25(1+c)(1+4c)(9+25c)}\ge0.}
\]

The central term is constant and satisfies the interpolation identity with
equality. Summing over zeros and multiplying by the three square-root factors
gives

\[
45S(11/10)\ge32S(1)+11S(3/2),
\]

or equivalently

\[
\boxed{S(1)\le\frac{45}{32}S(11/10)-\frac{11}{32}S(3/2).}
\]

## 4. E2.3: the \(S(\sigma)\) estimates

For real \(\sigma>1\), logarithmic differentiation gives

\[
X(\sigma)=\frac12\log|D_K|+3g(\sigma)+P_0(\sigma)-q_K(\sigma),
\]
\[
Y(\sigma)=\frac12\log|D_K|+3g(\sigma)-q_\chi(\sigma),
\]
\[
\boxed{S(\sigma)=\log|D_K|+6g(\sigma)+P_0(\sigma)-q_H(\sigma).}
\]

Thus the coefficient is \(6g\), and the discriminant coefficient is exactly
\(\log|D_K|\), not half of it.

For a degree-\(n\) field, the Dirichlet coefficients of \(q_F\) are nonnegative
and at most \(n\Lambda(n)\), because the sum of residue degrees above a rational
prime is at most \(n\). Hence

\[
0\le q_H(\sigma)\le6q_{\mathbf Q}(\sigma).
\]

### 4.1 The estimate at \(11/10\)

The recurrence \(\psi(x)=\psi(x+1)-1/x\) gives

\[
\psi(11/20)=\psi(31/20)-20/11.
\]

Using \(\psi(t)\le\log t\), \(\log(1+t)<t\), and \(\log\pi>1\),

\[
\psi(11/20)
\le\log(31/20)-20/11
<\frac{11}{20}-\frac{20}{11}.
\]

Therefore

\[
\boxed{g(11/10)
<\frac12\left(\frac{11}{20}-\frac{20}{11}\right)-\frac12
=-\frac{499}{440}<-1.}
\]

Also

\[
P_0(11/10)=\frac{10}{11}+10=\frac{120}{11}<11.
\]

Since \(q_H\ge0\),

\[
\boxed{S(11/10)<\log|D_K|+5.}
\]

### 4.2 The estimate at \(3/2\)

For the rational field,

\[
R_{\mathbf Q}:=P_0+g-q_{\mathbf Q}
=\frac{\xi_{\mathbf Q}'}{\xi_{\mathbf Q}},
\]

so RH and Section 2.3 give \(R_{\mathbf Q}(3/2)\ge0\). Since
\(P_0(3/2)=8/3\),

\[
\begin{aligned}
S(3/2)
&\ge\log|D_K|+6g+P_0-6q_{\mathbf Q}\\
&=\log|D_K|+6R_{\mathbf Q}-5P_0\\
&\ge\log|D_K|-\frac{40}{3}.
\end{aligned}
\]

Combining this with the three-point inequality and \(\log|D_K|<317\),

\[
\begin{aligned}
S(1)
&\le\frac{45}{32}(\log|D_K|+5)
-\frac{11}{32}\left(\log|D_K|-\frac{40}{3}\right)\\
&=\frac{17}{16}\log|D_K|+\frac{1115}{96}\\
&<\frac{33449}{96}
=348.427083333\ldots<350.
\end{aligned}
\]

All coefficients and signs in this computation are correct.

## 5. E2.4: \(Q\), the Cayley estimate, and the tail

Let \(a=175\) and

\[
B(s)=\frac{s-1}{s},\qquad
Q(s)=\frac{1-B(s)^2-B(s)(X(s)-Y(s))}{(a+X(s))(a+Y(s))}.
\]

### 5.1 Holomorphicity and the uniform bound

For \(\Re s>1/2\),

\[
|B(s)|\le1
\quad\Longleftrightarrow\quad |s-1|\le|s|.
\]

Since \(\Re(a+X),\Re(a+Y)\ge a>0\), the denominator is nonzero. At \(s=1\),
both \(X,Y\) are finite and \(B(1)=0\), so the displayed formula is already
analytic there and

\[
\boxed{Q(1)=\frac1{(a+X(1))(a+Y(1))}.}
\]

Writing \(U=a+X,V=a+Y\),

\[
Q=\frac{1-B^2}{UV}+B\left(\frac1U-\frac1V\right).
\]

For \(\Re U\ge a\), the point \(w=a/U\) lies in the disk

\[
\left|w-\frac12\right|\le\frac12,
\]

because this is equivalent to \(|2a-U|\le|U|\). The disk has diameter one, so

\[
\left|\frac1U-\frac1V\right|
=\frac1a|w_U-w_V|\le\frac1a.
\]

Together with \(|1-B^2|\le2\), this yields

\[
\boxed{|Q(s)|\le M:=\frac1a+\frac2{a^2},\qquad\Re s>1/2.}
\]

### 5.2 The numerator identity

The formulas in Section 4 imply, for \(\Re s>1\),

\[
P_0-X+Y=q_K-q_\chi.
\]

Also \(BP_0=1-B^2\) away from the removable expressions at \(0,1\). Hence

\[
1-B^2-B(X-Y)=B(q_K-q_\chi)
\]

and

\[
\boxed{Q(s)=\frac{B(s)(q_K-q_\chi)(s)}{(a+X(s))(a+Y(s))}}
\]

initially for \(\Re s>1\), then by analytic continuation where both sides are
analytic.

### 5.3 A fully explicit Dirichlet tail

Write the Dirichlet coefficients as

\[
q_K(s)=\sum_{n\ge1}\Lambda_K(n)n^{-s},\qquad
q_\chi(s)=\sum_{n\ge1}b_n n^{-s}.
\]

For quadratic \(\chi\), \(|b_n|\le\Lambda_K(n)\), hence

\[
|\Lambda_K(n)-b_n|\le2\Lambda_K(n).
\]

If the obstruction character is trivial on every prime ideal of norm \(<T\),
then all coefficients with \(n<T\) cancel. Prime powers are included:
\(N\mathfrak p^m<T\) implies \(N\mathfrak p<T\).

For real \(\sigma\ge2\), comparison term by term gives

\[
\begin{aligned}
|(q_K-q_\chi)(\sigma)|
&\le2\sum_{n\ge T}\Lambda_K(n)n^{-\sigma}\\
&\le2T^{2-\sigma}\sum_{n\ge T}\Lambda_K(n)n^{-2}\\
&\le2q_K(2)T^{2-\sigma}.
\end{aligned}
\]

At real \(\sigma\ge2\), \(X,Y\ge0\), so the denominator has absolute value at
least \(a^2\), and \(|B|\le1\). Therefore

\[
\boxed{|Q(\sigma)|\le\frac{2q_K(2)T^2}{a^2}T^{-\sigma},
\qquad\sigma\ge2.}
\]

Using \(q_K(2)\le3q_{\mathbf Q}(2)\), one may replace \(2q_K(2)\) by
\(6q_{\mathbf Q}(2)\). The fixed factor \(T^2\) is harmless. Equivalently, the
bound is \(C T^{-(\sigma-2)}\) with \(C=2q_K(2)/a^2\); either formulation has
exponential decay rate one in \(\sigma\log T\).

A direct use of \(q_H=q_K+q_\chi\) to dominate \(|q_K-q_\chi|\) would be
invalid at primes with \(\chi(\mathfrak p)=-1\). The correct majorant above is
\(2q_K\).

## 6. E2.5: PL, the limit, and final arithmetic

Fix \(T>1\), \(1/2<b<1\), and set

\[
F_b(z)=e^{z\log T}Q(b+z).
\]

The checked wrapper `exp_mul_norm_le_of_right_half_plane` requires regularity,
a uniform bound for \(Q\), and boundedness of the weighted positive real axis.
They hold as follows.

- On \(\Re s\ge b\), \(Q\) is differentiable in the interior and continuous on
  the closure; the denominator cannot vanish by the real-part bounds.
- The uniform bound is \(|Q|\le M\).
- If \(x\ge2-b\), then \(\sigma=b+x\ge2\), and Section 5.3 gives
  \[
  T^x|Q(b+x)|
  \le\frac{2q_K(2)}a^2}T^{2-b}.
  \]
  This proves the required `IsBoundedUnder` at `atTop`.
- The growth needed for the underlying right-half-plane PL theorem is at most
  exponential in \(|z|\), hence comfortably of order \(<2\).

Applying the result at \(z=1-b\) gives

\[
T^{1-b}|Q(1)|\le M.
\]

Let \(b\downarrow1/2\). No evaluation of \(Q\) on the critical line is needed;
only \(T^{1-b}\to\sqrt T\) is used. Thus

\[
\sqrt T\,Q(1)\le M,
\]

where \(Q(1)>0\) because \(X(1),Y(1)\ge0\).

Finally, \(S(1)=X(1)+Y(1)<350\) and AM--GM give

\[
(a+X(1))(a+Y(1))
\le\left(a+\frac{S(1)}2\right)^2<350^2.
\]

Consequently,

\[
\sqrt T\le M(a+X(1))(a+Y(1))
<M350^2.
\]

At \(a=175\),

\[
M=\frac1{175}+\frac2{175^2}=\frac{177}{30625},
\qquad 350^2=4\cdot30625,
\]

so

\[
M350^2=4\cdot177=708.
\]

Hence

\[
\boxed{\sqrt T<708,\qquad\text{equivalently}\qquad T<501264.}
\]

For a contradiction to non-generation by prime ideals of norm \(<T\), the
cutoff must therefore be chosen at least \(T=501264\), not \(T=708\).

## 7. Corrected proof skeleton

1. Establish completed-xi entireness, nonvanishing at \(0,1\), evenness after
   centering, order at most one, and the quotient identity for
   \(\xi_H/\xi_K\).
2. Prove the centered zero-product/logarithmic-derivative formula, including
   central zeros. Apply it to \(K,H\) and to the quotient. This yields
   \(\Re X,\Re Y\ge0\).
3. Sum the exact per-zero three-point identity to obtain
   \(45S(11/10)\ge32S(1)+11S(3/2)\).
4. Use the Dirichlet-series formulas, the digamma estimate, and rational-field
   positivity to prove \(S(1)<350\).
5. Define \(Q\) by the displayed Cayley expression. Prove its analyticity and
   uniform bound \(M=1/a+2/a^2\) on \(\Re s>1/2\).
6. Under the small-prime obstruction hypothesis, prove
   \(|Q(\sigma)|\le2q_K(2)a^{-2}T^{2-\sigma}\) for \(\sigma\ge2\).
7. Verify all hypotheses of the exponential-gap PL wrapper, apply it at
   \(1-b\), and let \(b\downarrow1/2\).
8. Use \(Q(1)=1/((a+X(1))(a+Y(1)))\), AM--GM, and the exact arithmetic
   \(M350^2=708\) to conclude \(\sqrt T<708\).

## 8. Gap and repair register

| Priority | Item | Audit result | Required repair |
|---|---|---|---|
| Critical | \(H_R'/H_R=O(R^{-1/2})\) from E2.2 | Not implied; direct scaling gives only \(O(R^{1/2})\) | Use the global even order-one zero product, or prove an equivalent vanishing-remainder theorem |
| Critical | Interpreting `708` as the norm cutoff \(T\) | Not the proved conclusion | State \(T<501264\), or call `708` the square-root cutoff |
| High | Central zeros and \(H_R(0)\) | Omitted in the prompt | Factor \(z^{2m}\), normalize \(H_R(0)\ne0\), and include central terms in all zero sums |
| High | Positivity of \(Y\) | True, but a casual subtraction of zero lists is incomplete | Apply the product argument directly to the entire quotient \(\xi_H/\xi_K\) |
| High | Weighted real-axis PL hypothesis | Not supplied by an unspecified `C` | Use \(|Q(\sigma)|\le2q_K(2)a^{-2}T^{2-\sigma}\) |
| Medium | Digamma inequality \(g(11/10)<-1\) | Correct | Use the exact recurrence/log bound giving \(-499/440<-1\) |
| Medium | \(Q\) at \(s=1\) | Correct; no hidden pole remains | Use \(\xi_F(1)\ne0\) and \(B(1)=0\) |
| Medium | Literal arithmetic equality with `708` | False unless \(S(1)=350\) | Write strict inequality before substituting the upper bound `350` |
| Low | Quadratic factors have modulus at least `3` on \(|z|=2R\) | Correct | Reverse triangle: \(4R^2/\gamma^2-1\ge3\) |
| Low | Three-point coefficients and final `700+8` arithmetic | Correct | No change |

The mathematical endpoint survives, but E2.2's suggested shortcut around a
global zero-product theorem is not presently a proof. Formalization should
therefore isolate the zero-sum/logarithmic-derivative representation as an
explicit unpaid analytic theorem rather than treating the proposed finite
truncation estimate as established.

## 9. Formalization update (2026-12-15)

`proof/RouteE/GenerationTheorem.lean` now compiles with two Lean threads. Its
checked endpoint is conditional:

```lean
theorem twoSpan_smallPrimeClasses_501264_of_analytic
    (hcore : ∀ O : QuadraticObstruction 501264, K28GenerationAnalyticInput O) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K 501264) = ⊤
```

The prime-norm version rewrites with the existing theorem
`OrdinaryGeneration.k28_twoSpan_smallPrimeClasses_eq_primeNorm`; it does not
apply the analytic argument to the wrong class set.

The module proves the following previously informal steps:

- `abs_dirichletQ_le_shift`: the general `T^(2-σ)` majorant for a Dirichlet
  series whose coefficients vanish below `T`;
- `abs_rayDifferenceCoeff_le_two` and `k28_abs_rayDifferenceQ_le`: the correct
  `2 Λ_K ≤ 6 Λ` majorant and the constant `6*rationalQ 2`;
- `k28_norm_qCayley_ray_tail_le`: the displayed bound for `Q`, conditional on
  its cleared numerator representation;
- `isBoundedUnder_exp_mul_of_tail_two`: the weighted positive-real-axis
  hypothesis needed by PL;
- `norm_qCayley_zero_real`: the direct value
  `‖Q(1)‖ = 1/((a+X)*(a+Y))` when `B(1)=0`;
- `exp_mul_norm_qCayley_at_one`, `sqrt_inverse_mul_le_of_exp_bounds`, and
  `pl_at_one_of_halfPlane`: evaluation at `z=1-b`, the limit `b ↓ 1/2`, and the
  exact `pl_at_one` inequality;
- `GenerationAnalyticInput.S_one_lt_350` and `.sqrt_lt_708`, followed by
  contradiction at `T=501264`.

One interface error was caught and corrected during assembly: `S_one` must be
the regular completed-xi logarithmic derivative at `1`. It must **not** be
defined by separately evaluating `P0` and `qH` at `1`, since both summands have
poles there (and Lean's unconvergent `tsum` is zero). The three-point interface
now keeps `S_one` separate and uses the Dirichlet expression only for
`σ=11/10,3/2`.

All retained declarations listed in the module's `assert_axioms_only` block,
including the PL/tail bridges and both conditional generation endpoints, use
exactly `[propext, Classical.choice, Quot.sound]`. There is no `sorry`, `admit`,
or `native_decide` in the new module. This is not an unconditional ERH or E0
result.

The remaining analytic inputs are explicit: paired-zero logarithmic-derivative
representations (including the quotient for `Y`), the Dirichlet-region identity
`xiLogDerivReal F σ = S logD (fieldQ F) σ` for `σ>1`, the required summability,
the completed-xi factorization and regularity of `Q`, and the three ERH witness
inputs. In particular, the generic `threePoint_S_of_pairedZero` in
`ZeroPositivity.lean` deliberately retains the Dirichlet-region identity as an
hypothesis; ERH alone does not prove it.

## 10. Center-at-one finite-zero-sum repair

The revised truncation proposal is compatible with the scalar interface above.
For
\[
P_R(s)=\prod_{|\rho-1|\le R}
 \left(1-\frac{s-1}{\rho-1}\right)^{m_\rho},
\qquad H_R=\xi_F/P_R,
\]
on the outer circle `|s-1|=2R`, reverse triangle gives
\[
\left|1-\frac{s-1}{\rho-1}\right|\ge
\frac{2R}{R}-1=1.
\]
Thus the reciprocal finite product has modulus at most one, and maximum modulus
controls `H_R` by the completed-xi growth. Central zeros must be included in
`P_R`; once `R>1/2`, `H_R` is nonzero at the base point `s=1/2`. Under ERH the
selected zero set is symmetric about `1/2`, so `H_R(1/2+z)` is even and
`(H_R'/H_R)(1/2)=0`. Without ERH one must explicitly symmetrize the selected
zero set before asserting this evenness.

There is an important precision in the claimed remainder estimate. BC+Cauchy
first gives a bound `O(A_R/R)` for the logarithmic-derivative remainder on a
large disk. The extra factor `1/R` comes from applying the Schwarz lemma on a
disk centered at `1/2`, using the zero of the remainder there:
\[
|g_R(s)|=O_s(A_R/R^2).
\]
This second step must be written explicitly; BC+Cauchy alone would not repair
the original scaling criticism. With `A_R=O(R^α)`, `α<2` (in particular the
known `O(R^(3/2))` growth), the remainder tends to zero.

Consequently the proposed limiting representation
\[
X_F(s)=\lim_R\sum_{|\rho-1|\le R}\frac{m_\rho}{s-\rho}
\]
is sufficient. Under ERH, `Re (s-ρ)>0` and every summand has nonnegative real
part. The factorization `ζ_H=ζ_K L_χ` gives `m_H(ρ)≥m_K(ρ)`, so the same limit
argument applied to the difference proves `Re Y≥0`; finite zero sums also prove
the three-point inequality before taking the limit.

This revision does **not** require any change to `GenerationAnalyticInput`.
`PairedZeroLogDerivRepresentation` may remain one sufficient implementation,
but a center-at-one limiting-zero-sum theorem can instead directly discharge
`X_nonneg`, `Y_nonneg`, and `threePoint`. It does not discharge the independent
Dirichlet-region identity `hS`, summability, the analytic properties of `Q`, or
the ERH witnesses. The revised truncation itself is a mathematical repair under
review here, not a new compiled Lean result.
