# PARI 2.17.3 `bnfcertify(...,1)`: exact scope and a scoped no-go

## Verdict

The primary documentation and source resolve the previously ambiguous semantics:

* If `bnfcertify(bnf,1)` returns `1`, the **true** class group $C$ is certified
  (without GRH) to be a quotient of the computed finite group $H$. This is the
  useful direction for an upper bound on 2-rank. It does not certify $H=C$,
  the class number, the regulator, or the units.
* Flag 1 returns before PARI's unit-certification phase. Fundamental units
  are genuinely unnecessary for this one-sided class-group statement.
* It is not a localized or 2-primary-only algorithm. In 2.17.3 it calls
  `bnftestprimes` at the unconditional Zimmert class-generation bound before
  returning. No K28 run was attempted.
* The natural weakening “every class has an odd multiple in the candidate
  subgroup $B$” is mathematically valid, but is **exactly equivalent** to
  surjectivity of $B\to C/2C$. Applied to the existing candidate factor base,
  it is the original missing mod-2 generation statement, not a bypass of it.

Thus this is a scoped negative result for a small localized `bnfcertify`
shortcut, not a claim that no other class-group algorithm exists. A real
K28 quotient certificate returned by PARI would be GRH-free evidence, but no
such certificate is supplied here.

## 1. Primary source and exact implementation path

Source: official PARI/GP 2.17.3 release
<https://pari.math.u-bordeaux.fr/pub/pari/unix/pari-2.17.3.tar.gz>,
SHA256 `8d9c4fcd584c468d27e0f23c36836587284452094c4b1c404c20c4b810462dcb`.
`git ls-remote https://pari.math.u-bordeaux.fr/git/pari.git` gave annotated tag
`161b3c4c056fbffaddce334b15a3f4ed3eafc739`, dereferenced commit
`708fa90a7dff1a5a7b8bbd3c74b008014fae85d4`.
The official manual entry is
<https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#bnfcertify>.
Exact numbered excerpts are in `pari-2.17.3-source-excerpts.txt`.

The manual states for nonzero flag: “only certify that the class group is a
quotient of the one computed in bnf”, and explicitly says units are no longer
needed. The source shows what is and is not executed:

1. `src/basemath/buch3.c:1221` computes
   `B = zimmertbound(nf_get_disc(nf), N, nf_get_r2(nf))`.
2. Line 1236 calls `bnftestprimes(bnf,B)`.
3. Line 1237 is `if (flag) return 1;`.
4. Only afterwards do lines 1239–1268 call `bnf_build_units`, bound the unit
   index, and perform phase 2.

For degrees at most 20, `zimmertbound` (`buch3.c:684-728`) uses the constant
`exp(-c[N-2][r2])*sqrt(abs(D))`, rounded up. In particular the totally real
cubic entry is `c[1][0]=1.71733859`. For degree greater than 20 it falls back
to the Minkowski expression (`buch3.c:673-679`). It is therefore more precise,
though slightly less convenient, to describe flag 1 as enumerating to the
**Zimmert** bound rather than always to Minkowski's bound.

`src/basemath/buch2.c:2869-2941` loops over rational primes through `B`, gets
prime ideals of norm at most `B`, and tests membership in the computed factor
base using `SPLIT`. It omits a final unramified prime using the principal
product `(p)`, and omits automorphism translates; these optimizations do not
change the generation input. There is no prime $\ell$, 2-primary, S-class, or
odd-saturation parameter in `bnfcertify0`.

The debug control visibly confirms the branch: flag 1 prints only
`PHASE 1 [CLASS GROUP]`; flag 0 then prints `PHASE 2 [UNITS/RELATIONS]`.

## 2. Two finite-group lemmas

Write $r_2(A)=\dim_{\mathbf F_2}(A/2A)$ for a finite abelian group $A$. For
finite abelian groups this equals $\dim_{\mathbf F_2}A[2]$.

### Lemma 1 (a quotient certificate gives an upper bound)

A surjection $\pi:H\twoheadrightarrow C$ induces a surjection
$H/2H\twoheadrightarrow C/2C$. Consequently
$r_2(C)\le r_2(H)$. If $C\twoheadrightarrow C_S$ is the canonical surjection
to an S-class group, then also $r_2(C_S)\le r_2(H)$.

**Proof.** For $h\in H$, $\pi(h+2H)=\pi(h)+2C$, so the induced map is well
defined and surjective. Compose with $C\twoheadrightarrow C_S$ and again
reduce modulo 2. $\square$

This is precisely the direction needed for `classTorsionRank2`; no equality of
$H$ and $C$ is needed. The existing Lean theorem
`Elkies28.ClassLocalization.twoRank_le_of_surjective` proves the rank step and
`classTorsionRank2_integer_le` proves the S-integer comparison. No duplicate
adapter was written here.

### Lemma 2 (odd-power saturation is the mod-2 condition)

For finite abelian $C$ and a subgroup $B\le C$, the following are equivalent:

1. $B\to C/2C$ is surjective;
2. $C/B$ has odd order;
3. for every $c\in C$ there is an odd positive integer $m$ with $c^m\in B$
   (multiplicative notation).

**Proof.** If (1), every $cB$ can be written as $(dB)^2$, so squaring is
surjective on the finite group $C/B$. Squaring is therefore an automorphism;
a finite abelian group of even order has an element of order 2, so $C/B$ has
odd order. If (2), Lagrange gives (3) with $m=|C/B|$. If (3), every element
of $C/B$ has odd order; the exponent, hence the order, of this finite abelian
group is odd. Finally, if (2), squaring is invertible on $C/B$. Given $c$,
choose $d$ with $cB=(dB)^2$; then $c=d^2b$ for some $b\in B$, proving (1).
$\square$

In particular, if a computed presentation $H$ surjects onto $B$ and any of
these conditions holds, the composite $H\to C/2C$ is surjective and Lemma 1
still applies. Full generation $B=C$ is sufficient but not necessary.

**Why this is not a new Elkies mechanism.** Let $B$ be generated by the
candidate prime ideals. Condition (1) is literally “these primes generate
$C/2C$”. Odd-power language does not weaken that assertion. A custom checker
could save unit work and odd-torsion work, but within this scheme it must still
prove exactly that assertion, or enumerate enough prime ideals through an
unconditional class-generation bound to prove it. This is the exact blocking
input.

## 3. Complete controls (GP/PARI 2.17.3)

Run:

```sh
gp -q < bnfcertify-control.gp > bnfcertify-control.log 2>&1
```

A second run was byte-identical, and the log contains no GP error diagnostics.
The initial `new stack size` line is only the requested parisize warning.

### A. Units really are omitted

For the manual's polynomial `x^3 + 2^2^3 + 1`, the log records
`DOC_FIELD_FU_TYPE=t_INT`, `DOC_FIELD_FU_PLACEHOLDER=1`, and
`DOC_FIELD_FLAG1=1`. Thus flag 1 succeeds with the unit placeholder `0`.
This control does not claim any nontrivial class-group equality.

### B. Exact class group and its localized quotient

For $K=\mathbf Q(\sqrt{10})$, the log gives discriminant $40$ and computed class
group $C_2$. Both `bnfcertify(k,1)` and full `bnfcertify(k)` return 1; the
latter, not merely flag 1, is what certifies the full class/unit data used in
this toy equality. For the prime $P$ above 2:

* `P_CLASS_COORD=[1]~`, so $[P]$ is the nontrivial generator;
* exact ideal HNFs give $P^2=(2)$;
* after full certification, `bnfsunit(k,[P])[5]` gives localized class group
  `[1, [], []]`.

Hence the complete control is
$C=C_2$, $r_2(C)=1$, $C\twoheadrightarrow C_S=1$, $r_2(C_S)=0$.
It also illustrates that flag 1 supplies an upper rank bound, not the exact
localized group.

### C. Strict odd-power versus full-membership example

For $\mathbf Q(\sqrt{-23})$, full certification returns 1 and the class group
is $C_3$. For the listed prime $Q$ above 2, the log gives
`Q_CLASS_COORD=[1]~` and `Q3_CLASS_COORD=[0]~`. Thus $Q$ is nonprincipal but
$Q^3$ is principal. Taking $B=1$, this realizes Lemma 2(3) with odd $m=3$,
while $Q\notin B$; both groups modulo 2 are trivial. This is the smallest
control showing that odd saturation can be strictly weaker than membership
without changing the mod-2 conclusion.

All outputs are in `bnfcertify-control.log`; hashes are in `SHA256SUMS`.

## 4. Consequence for the requested Elkies input

Let $C=\mathrm{Cl}(\mathcal O_{K28})$ and let $C_T$ be the class group of the
actual localized `T.integer` ring. The canonical ideal-extension map is a
surjection $C\to C_T$. Therefore a returned PARI flag-1 certificate
$H\twoheadrightarrow C$ would imply

$$\mathrm{classTorsionRank2}(T.\mathrm{integer}) = r_2(C_T) \le r_2(H),$$

with no GRH, ERH, BSD, or full-unit certificate. Further already-justified
quotients could only improve the upper bound.

However, **no feasible alternative certification of the required 13 bound is
established**. The implemented routine still needs its exhaustive Zimmert-bound
phase, and the proposed localized odd-power variant requires precisely the
missing surjection onto $C/2C$ (after which one can localize). Neither matrix
nullity nor an uncertified conditional `bnf` supplies that surjection. This is
the strict scope of the no-go: it rules out treating PARI flag 1, or odd-power
saturation alone, as a mechanism bypassing class generation.

No K28 `bnfinit`, M4RI rerun, matrix-nullity-as-generation argument, new Lean
axiom, `sorry`, `native_decide`, `opaque`, or upstream MW assumption was used.
