# First actual prime-fibre certificate: p=3 has exactly three above

**Status: a complete, independently rebuilt finite K28 splitting proof, plus
uniform literal under-fibre transport.  Only one of twelve required summands is
computed; the total 26 and localized gS≤12 remain open.**

## Arithmetic at p=3

`K28PrimeThree.card_primesOver_three` proves

$$\#\{\mathfrak p\subset\mathcal O_{K28}\mid (3)\}=3.$$

It is not a PARI root count.  The source proves a general conductor/different
bound: if θ generates the number field, its `RingOfIntegers.exponent` divides
`|Norm(minpoly'(θ))|`, using `conductor_mul_differentIdeal`.  At the actual K28
root:

* integrality and generation of the field by θ are proved, not inferred from a
  maximal-order basis;
* the explicit multiplication matrix of `3θ²+A` over (1,θ,θ²) gives
  `Norm(h'(θ))=4A³+27C²`;
* this exact integer is not divisible by 3 (ordinary `norm_num`), hence the
  exponent is coprime to 3;
* Kummer–Dedekind gives `primesOver (3) ≃ monicFactorsMod θ 3`;
* the mod-3 polynomial is exactly X(X+1)(X+2).  Normalized factors are three
  linear irreducibles, and the piecewise direct-evaluation checks prove
  distinctness as well as exhaustion.  Type-correct counting after reversing
  `Nat.card` gives 3.

The matrix calculations track which row/column carries each coefficient:
constant −3C on θ⁰ and −2A on θ¹, plus A on θ⁰, not variant presentations with
silent sign variations.  Crucially `exponent_dvd_norm_derivative` has no extra
`ℤ[θ] = 𝓞_K` hypothesis.

## Every literal under-fibre has a usable K28 presentation

`PrimeThreeLiteral.card_underFiber_eq_K28_span_natGenerator` transports every
literal factor under-fibre to the corresponding K28 prime ideals above
`(natGenerator v)`.  It uses actual ideal maps through the proved factor-ring
equivalence, then verifies that the under/LiesOver base ideal interpretation
commutes with `Rat.IsIntegralClosure.intEquiv`.  It is not just a borrowed
height-one isomorphism or an untested base-lies-over assumption.

Consequently, at the legitimate base place `v3` (whose generator is proven to
be 3 and satisfy literal badPrimes membership), the first real under-fibre has
cardinal 3.  `card_underFiber_v3bad` places this in the exact bad-prime
subtype used by the remainder of the 26-place sum; `primesOver` fibres in
both forms are by direct `Nat.card` isomorphisms, not claimed equalities from
indices without base compatibility.

## Verification and boundary

Both source files were recomputed with freshly generated olean in 5.10s and
6.54s.  Six principal declarations in each are all contained in
`{propext, Classical.choice, Quot.sound}`.  The final member hash/log receipts
in `checks/SHA256SUMS` are included.  Its scope is this finite splitting theorem only; no numerical Selmer or GRH
implication is silently supplied.

Only this summand is discharged.  Next first unfinished: the actual p=2 fibre,
then p=5,..., P2.  Each still needs a splitting/group-index proof, modular
distinctness and exhaustion in the actual objects.  The ordinate `g_S≤12`, GRH
generation and every downstream NormSel/rank arithmetic remain genuinely open.
