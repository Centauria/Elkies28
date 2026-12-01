# Localized class-rank matrix after the norm-square reduction

**Status: checked finite F2 computation with a precisely conditional class-group
interpretation.  No unconditional class-rank bound, no completed Selmer bound,
no `rank_elkies28` solution.**

**Update (2026-12-01, historical scope of this report):** parts of the later
narrative below ask for `g_S ≤ 12`. The subsequently completed real-sign
functional and `dim W = 2` certificate **refute that target unconditionally**.
They use the still-relevant restricted rank `g_S0 ≤ 15` and exact localization
kernel to obtain the sharp condition `g_S ≤ 13`; then the real-sign Kummer
functional closes `rank = 28` from it. The old three-independent-cut and
`≤12` helpers must not be cited as live requirements. The restricted matrix
and its conditional `g_S0 ≤ 15` interpretation remain valid mathematics.

## Why this computation was needed

The accepted odd-degree norm results give the *candidate* S-unit accounting

$$26+2+1-(12+1)=16,$$

and, for the generic norm-restricted closed S-integral model, an upper term
`16+g_S` where `g_S = dim_F2 Cl(O_{K,S})[2]`.  This needs actual S-unit/norm and
field/factor interfaces before it becomes a numerical theorem about the curve's
`NormRestrictedSelmer`; those obligations are not hidden here.

A rank bound 28 through that candidate formula would require `g_S<=12`.  The
original KSW nullity-20 computation concerns the ordinary class group, not this
localized object.  We therefore explicitly localized its certified relation
matrix, rather than repeating the old full rank calculation.

## What was computed

The KSW factor base of 92,945 degree-one ideals leaves 92,638 columns after the
previously checked empty-column deletion.  Exactly **17** of those retained
columns lie above the 12 bad rational primes: 17 small-prime ideals above
`2,3,5,7,11,13,17,19,48463`; no column lies above either of the other three bad
primes, including `20650099`.  The three large primes absent from this basis
are `20650099`, `ElkiesBK.P1`, and `ElkiesBK.P2`, the remaining discriminant
factors.

Removing these 17 columns leaves 149,155 rows and 92,621 columns.  Two separate
calculations agree:

1. Restricting the 17 coordinate functionals to the already checked
   20-dimensional right kernel of the original matrix gives a 17-by-20 matrix
   whose F2 rank is **5**.  A quotient by these 17 classes therefore has nullity
   `20-5=15`.
2. Direct M4RI elimination on the new 149,155-by-92,621 CSR matrix gave
   `rank=92606`, `right nullity=15`, identically equal to
   `92621-15=92606`.  It also returned 15 independent free-normalized right
   kernel vectors.  The M4RI wrapper independently rechecked each against all
   original rows, and fresh standard-library Python did the same.

`BuildLocalized.py` also reconstructs the old reduced matrix and verifies its
original hash, checks all old 20 kernel vectors against all 149,155 rows, checks
the selected labels literally, and confirms that no valuation record exists for
any of the three large bad primes.

Persistent artifacts:

* `BuildLocalized.py`, `BuildLocalized.log`: independent reconstruction,
  small-dual computation and full old-kernel recheck;
* `data/RelationLocalized.csr`, hash
  `26c8ef8f472e942b54cfcc327675dfc38ca94d114e813dd55f9dec434a943e00`;
* `data/LocalizedResult.json`: rank/nullity and source summary;
* `data/RelationLocalized.kernel.txt`: all 15 returned kernel vectors;
* `LocalizedRank.log/.time`: direct M4RI output and resource record.  The run
  took 369.427 s, with peak RSS 1,701,044 KiB.  The C wrapper is the previously
  positive/negative-controlled `FullMatrix/M4RIRank.c`, compiled with
  `-D_POSIX_C_SOURCE=200809L -std=c11 -O3`.

## Class-group interpretation and the precise missing data

Let `S0` consist of the 20 primes above the nine small bad rational primes.
These nine primes have 17 degree-one primes; at 7, 11, and 13 the second prime
has residue degree two.  At these last three the maximal-order decomposition is
`(p)=p1*p2`, with both ramification exponents one.  Since `(p)` is principal,
`[p2]=[p1]` in `Cl(K)/2Cl(K)`.  Killing all 17 degree-one primes consequently
kills the three residue-degree-two primes as well.

Under the **same quadratic Dedekind GRH generation hypothesis** and the
previously verified 149,155 principal-ideal identities, the old certificated
factor base still supplies a surjection onto the S0-localized class quotient.
The new relation matrix then proves the mathematical upper bound

$$g_{S_0}=\dim_{\mathbb F_2}\operatorname{Cl}(\mathcal O_{K,S_0})[2]
\;\le\;92621-92606=15.$$

This uses rows as known relations: it does not require proving that those rows
are complete.  It does not assert `g_S0=15`; 15 is the exact new matrix nullity,
while 15 is an upper bound on the conditional class-group invariant.

For the full 26-place set S, the three large rational primes have decomposition
`(p)=r^2*u` with residue degree one.  In the mod-2 quotient,

$$[u]=-2[r]=0,$$

so only the three large **ramified** prime classes remain unknown.  The original
relation payload never locates these classes.  In particular the same inputs
give at most `g_S<=15`, and once the missing S-unit/norm interface is supplied,
the generic norm formula would still only yield `16+15=31`.

**The sharp new finite obligation is therefore:** exhibit the three large
ramified prime classes in a small-generator/localized presentation and prove
that they cut three independent F2 dimensions.  Such a certificate would imply
`g_S<=12`, and the candidate dimension formula would then become 28.  Nonzero
images individually are not enough if their span has rank below three.  No such
class vectors have been obtained.

## Bounded big-prime probe: no clean relation found

`BigPrimeProbe.gp` considers the repeated-root element `x-r` at each of the three
large discriminant primes.  For each, it verifies the actual norm identity
`N(x-r)=-h(r)` and obtains local valuations `[1,0]` at the two degree-one
primes.  The residual norms after removing those large-prime contributions have
76, 83, and 152 digits, respectively.  A bounded factorization still leaves
large unfactored cofactors.

These candidate principal ideals therefore do **not** yet express the ramified
prime classes in the old small factor base.  The outputs are
`BigPrimeProbe.log/.stderr`; a bounded factorization's residual cofactor is not
silently called prime or composite.  No default `bnf`, unbounded relation search,
or random-restart family was tried again.

## What remains outside this certificate

* Quadratic Dedekind GRH and factor-base generation are still inputs; nullity
  alone does not prove generation.  The newly reported ERH source's three extra
  literature axioms do not satisfy the target's axiom restriction.
* The actual S-unit/norm-kernel and algebraic-factor identifications needed to
  interpret `16+g_S` as a bound on the curve's `NormRestrictedSelmer`.
* All three large ramified class vectors and their rank in the localized
  presentation, unless replaced by an actual local-Kummer argument.
* The eventual axiom-free Lean relation/generation import and the official exact
  target proof.

Accordingly this computation narrows the gap; it does not change the main ledger
gate from `NOT YET`.
