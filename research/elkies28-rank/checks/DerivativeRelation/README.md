# Derivative relation for the three large ramified primes

**Status: an independently repeated exact principal-ideal calculation and a
precise scoped no-go result.  It is not a new Selmer or rank upper bound and it
is not a Lean formalization of the number-field ideal identity.**

## The identity

For the same maximal-order K28 model used throughout this project, let `theta`
be a root of the displayed monic `h`, let `r1,r2,r3` be the unique ramified
degree-one primes above the three large bad rational primes, and let `S0` be
the 20 primes above the nine smaller bad rational primes.  Then

$$(h'(\theta))=J_{\rm small}\,r_1r_2r_3,$$

where every prime ideal of `J_small` lies above
`{2,5,7,11,13,17,19,48463}`, hence is in `S0`.

`DerivativeRelation.gp` reconstructs the principal ideal.  It calculates the
actual `nfeltval` valuations over
`{2,5,7,11,13,17,19,48463}` and the three large primes, multiplies the
corresponding prime powers, and compares the complete principal-ideal HNF.
The large-prime local data are `[e,f]=[2,1],[1,1]`, and derivative valuations
are `[1,0]`, respectively.  `DerivativeArithmetic.py` independently checks the
integer discriminant/index factorization, exact repeated-root formulas and
why all remaining rational prime support is confined to the small list.

The coordinator also wrote and ran a separate `IndependentRelation.gp`.  It
selects ramified ideals by `e=2` rather than accepting the member's ordering,
uses PARI `isprime` for all listed primes, independently rebuilds every small
factor, multiplies the three selected ramified primes, and compares HNF,
ideal norms, and `h'(theta)/R` with `J_small`.  No errors other than the normal
PARI stack warning occurred; the run took 0.03 s with 18,120 KiB maximum RSS.
Two errors in its first draft (reserved `I` and unsupported `assert`) were
rejected rather than accepting its premature sentinel; the final clean run is
`IndependentRelation.log/.stderr/.time`.

The member source, its reproduction, the new independent certificate and all
three final outputs are retained here; `MemberSHA256SUMS` authenticates the
original raw inputs and reports.

## Consequence in the actual class-group quotient

In the ordinary ideal class group, the exact ideal identity gives
`[J_small][r1][r2][r3]=1`.  Localizing at `S0` kills every prime in the support
of `J_small`.  Therefore in the genuine `Cl(O_K,S0)/2 Cl(O_K,S0)`,

$$[r_1]+[r_2]+[r_3]=0.$$

The same relation persists in every further quotient, including the full-S
quotient.  Consequently the three *actual class images* have F2-span dimension
at most 2.  The planned requirement that these three classes independently cut
three dimensions in the actual localized quotient is impossible.

This is independent of GRH, factor-base generation, and any rank or Selmer
assumption.

`formal/DerivativeRelationNoGo.lean` kernel-checks the remaining abstract
linear-algebra statement in an arbitrary F2-module: if `x+y+z=0`, then the
three vectors cannot be linearly independent (use the nontrivial coefficient
vector `(1,1,1)`).  It compiles with only the standard three axioms.  **The
field-specific principal-ideal computation is external GP arithmetic, not a
Lean theorem.**  The source explicitly records this distinction.

## What this does and does not change

The previous desire to use those three actual classes to cut from the
conditional `g_S0<=15` to `g_S<=12` is now ruled out.  If one also obtains
correct actual-class vectors and shows their span dimension exactly 2, then
that would yield at most `g_S<=13`; this report proves neither `dim span>=2`
nor any equality.  The three actual classes themselves need not each be
nonzero.

An incomplete presentation can behave differently.  If `C -> Cl(O_K,S0)/2`
is merely surjective with unknown relation kernel `N`, three lifts could have
rank 3 in `C` even though they sum into `N`.  Lift rank alone cannot imply
rank 3 in the actual class group, and the present no-go does not forbid a
stronger presentation-level argument that actually analyzes `N`.  These two
statements must not be conflated.

## Remaining work

* Any useful improving alternative must supply a local-Kummer condition, a
  stronger invariant of the genuinely localized quotient, or a fully certified
  treatment of the incomplete presentation and its kernel.
* The current result supplies no new `g_S` numeric bound and does not justify
  changing candidate `16+15=31` to a proven Selmer bound.
* The actual e28Normal/factor to ordinary K28/S-unit/norm interface, the
  full-rank/generation inputs, and the unconditional exact target are all
  still open.
* The remaining members' directions continue to address those interfaces,
  local Kummer data, and independently verifiable certificate mechanisms; this
  submission is not licence to claim the final Elkies rank theorem.
