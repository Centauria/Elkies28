# Exact counterexample to universally identifying norm-closed with canonical Selmer

**Status: a verified mathematical counterexample and comparison formula, not an
Elkies28 counterexample or a numerical result about its unfinished Norm bridge.**

## Ordinary factor-level norm model

For an irreducible short cubic Weierstrass model E:y^2=f(x), let K=Q[x]/(f),
let T be the bad rational primes shared by the closed and minimal model, and S
all primes of K above T.  The closed S-integral group has F2 dimension
`rank(O_K^*)+|S|+1+g_S` by the already checked Kummer/unit/class exact sequence.

The norm on this closed group has image exactly the rational T-unit closed
subgroup.  Away from T, even valuations plus residue-degree weights force norm
valuation parity zero.  Conversely any rational T-unit square class c maps as
a constant in K to N(c)=c^3, which is c's class modulo squares for degree 3.
Thus its norm image has dimension |T|+1 and norm-restricted dimension

`d_nr = rank(O_K^*)+|S|-|T|+g_S`.

When E(Q)[2]=0, `u(E)` is also the cubic unit rank (2 for positive discriminant,
1 for negative), giving

`d_nr = u(E)+g_S+sum_{p in T}(n_p-1)`.

Compare this with Brumer–Kramer/KSW for the canonical local-Kummer-defined
`Sel_2(E/Q)`:

`B_BK = g+u+#Phi_m+sum_{p in Phi_a}(n_p-1)`.

Then

`d_nr-B_BK = g_S-g+sum_{p in T\Phi_a}(n_p-1)-#Phi_m`.

So ordinary norm restriction does not automatically impose the canonical BK
inequality; its class-localization and multiplicative-splitting terms matter.

## A concrete real elliptic curve

Use `E:y^2=x^3-x-1`, `K=Q[x]/(x^3-x-1)`.  The monic cubic has no rational root,
so irreducibility and trivial E(Q)[2] follow.  `CounterexampleProbe.gp` was
replayed independently and confirms:

* disc(f)=disc(K)=-23, signature `(1,1)` and unit rank 1;
* `bnf.no=1` and `bnfcertify(bnf)=1`, hence class rank g=gS=0;
* one inert prime above 2, `(f,e)=(3,1)`;
* two primes above 23, `(x+13)^2(x+20)` mod 23, hence n23=2;
* `E.disc=-368=-2^4*23`, the same global minimal model from `ellglobalred`;
* Kodaira `I1` at 23 and additive reduction at 2; trivial E torsion.

Therefore Phi_m is empty (the multiplicative prime 23 has odd Delta valuation),
Phi_a={2}, n2=1, and the genuine canonical-BK bound is

`B_BK=0+1+0=1`.

Yet the ordinary S-integral norm-closed group has

`d_closed=1+3+1=5`, `dim norm-image=2+1=3`, `d_nr=5-3=2`.

This proves `d_nr=2>1=B_BK`: ordinary norm restriction alone cannot universally
be identified with canonical Sel2 or inherit the BK upper bound.

A separate standard Minkowski constant check gives about 1.35694<2 for the
-23 cubic field, consistent with class number 1 independently of the existing
PARI certification.  Fresh repeated-root expansion verifies the mod-23
factorization and derivative values without relying on `factormod` labels.
The fresh replay took 1.58 s, max RSS 13,428 KiB; no GP diagnostics were
present and all original source hashes match.  No GRH was used.

## Consequences and limits

For the proposed Elkies28 ordinary factor model (only after its separate H2
bridge is supplied), |T|+1=13 and |S|=26 yield the previously seen candidate
`16+g_S`, not an established `dimNormRestrictedSelmer` theorem.

This counterexample does not show that Elkies28 has g_S>12, that its focused
candidate 16+g_S is false, or that genuine local Kummer conditions fail.  It
refutes only the widespread shortcut of applying BK to an arbitrary generic
closed/norm object.  The number-field counterexample calculations are external
PARI/GP receipts, **not new Lean declarations**.

Retained evidence: `CounterexampleProbe.gp`, the independent replay log/time,
member report, and text extracts `KSW-section3.txt`, `BSTTZ-section5.2.txt`.
KSW explicitly defines canonical Sel2 by all local Kummer images and gives its
sharp BK parameters.  The cited independent source gives the coarser BK bound.
The requested original Project Euclid page presented a human challenge, which
was not bypassed; no line-by-line audit of the 1977 paper is claimed.
