**Status: NOT YET — no proof or refutation of the exact unconditional Lean target.**
The ledger gate was run and reports exactly: `NOT YET: the goal #1 is open`.

## Target and conclusion

The requested declaration is `EllipticCurveRank.WeierstrassCurve.rank_elkies28`, i.e.
`Module.finrank ℤ elkies28.Point = 28`, at FormalConjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. No `OMA.solution`, `OMA.disproof`,
proof PR or placeholder submission was produced. The mathematical obstruction is the
unconditional upper bound `Module.finrank ℤ elkies28.Point ≤ 28`.

## Established results

1. **Rigorous lower bound.** `checks/LowerBoundLocal.lean` preserves the complete
   public 8,155-line lower-bound proof, replacing only its import by a local
   curve/discriminant shim and spelling out the final lower-bound statement instead of
   using `type_of%`. Direct diff showed no other proof changes. The compile took
   41.13 s and 7,765,912 KiB maximum resident memory, exited 0, and reported exactly
   `propext`, `Classical.choice` and `Quot.sound` for `OMA.solution`, `cert28_valid`
   and `rank28`. See `checks/LowerBoundLocal.log`. The upstream theorem containing
   `sorry` was not used as an assumption.
2. **Independent point-independence certificate.** Running
   `checks/F2Independence.sage` under Sage 10.8 took 1.90 seconds and produced the
   same output byte for byte as `checks/F2Independence.txt`. The reduction
   homomorphism over 23 good primes produces a 28×29 matrix of rank 28 over F_2.
   A relation with an odd coefficient is ruled out by that rank; an even relation
   can be divided by two repeatedly. This proves the 28 points are Z-independent
   without using numerical heights or GRH.
3. **Torsion and semantics.** Independent two-method residue enumeration gives
   `#E(F_23) = 33` and `#E(F_29) = 40`. These are good primes, so torsion order
   divides their gcd, 1. The discriminant, IsElliptic instance, additive group and
   Z-module structures were compiled in `checks/StatementAudit.lean` and
   `checks/GroupRankBridge.lean`. The generic lemmas include
   `finrank ℤ A = finrank ℚ (ℚ ⊗[ℤ] A)` with no finiteness hypothesis. Ultramath m3's
   28-point `Nonsingular` and `Nodup` proofs also compiled with only standard axioms.
4. **Exact conditional obstruction.** Klagsbrun–Sherman–Weigandt's GRH result uses
   `rank ≤ dim Sel_2 ≤ g + u + n = g + 2 + 6`, where
   `g = dim_F2 Cl(K28)[2]`. Elkies' points force `g ≥ 20` unconditionally. GRH is
   needed only for the class-group generating bound yielding `g ≤ 20`. The reduced
   polynomial in KSW equation (12) has the exact 138-digit field discriminant
   `306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184`.
   The reported GRH factor-base bound is 1,202,639, whereas a Minkowski-scale
   unconditional generating bound is about 10^68. An analytic-rank computation has a
   separate GRH dependence, and moving from analytic to algebraic rank would require
   the rank part of BSD; that is not the mechanism used by KSW for their GRH-only
   algebraic result.

## Checks performed

- Direct Lean 4.33.1 compiles and axiom checks for the complete local lower-bound
  certificate, focused statement audit and generic rank bridges.
- Exact Python and C finite-field enumerations, tested against each other;
  independent integer verification of the curve equation for all 28 published points.
- An independent exact Sage F_2 computation, including comparison of the complete
  certificate output against the submitted version.
- Exact SymPy discriminant and field-index computations, including the different
  polynomial normalizations and the 2-adic local reduction confirmed in Sage.
- Seven independent status assessments accepted only after reading, requested
  corrections and rerunning substantive checks. Rejected preliminary reports contained
  erroneous BSD/GRH logic, discriminants, point counts, incomplete numerical-height
  arguments and/or formalization-status claims; those errors were not adopted.
- Best-effort existing-work screen: Palomar returned no EllipticCurveRank entries; no
  exact target proof was found on `lefttosolve2/open-math-agents` main or in the open
  exact-proof PR search. Open PR 103445 is only a reduction into the same lower and
  upper bounds; no duplicate reduction was submitted.

## What remains open and what was not checked

No unconditional class-group 2-rank or 2-Selmer upper-bound computation was found or
completed. GRH was never silently assumed, and no conditional input was promoted to
an unconditional proof. Numerical height pairings without interval error bounds were
used only as supplementary evidence, never as a proof.

The official submission checker was not run on the exact target because no candidate
proof exists. The shared FormalConjectures Lake setup failed while trying to reset its
read-only dependency symlink; instead, the exact proof content was independently
compiled with a small, audited local shim. This is meaningful verification of the
lower-bound proof semantics, but it is not an official submission check or a claim of
source independence. No assertion is made that the target is independent of ZFC or
that a future proof is impossible.

After the lower-bound and F_2 checks, a check of the exact goal by another model is
redundant with the seven accepted assessments and no result was used to close entry
#1. Remaining searches were stopped at this settled negative assessment rather than
restarted indefinitely.

## Sources looked up

Palomar query `https://data.palomar-registry.org/api/v1/results?q=EllipticCurveRank`;
FormalConjectures at the pinned commit; `lefttosolve2/open-math-agents` main files and
open PR search, especially PR 103445 and the merged lower-bound file;
Klagsbrun–Sherman–Weigandt, arXiv:1606.07178; Elkies, arXiv:0709.2908;
Dujella's `rk28.html` and current `rankhist.html`; ICARM curve 11 and related rank
records; Michael Stoll's EllipticCurves and Mehta's EllipticCurveRank projects.

The desk received the same findings in note #624606 and the lease was released with
reason `missing_lemma`. The Ultramath board's `solved` label denotes completion of
its assessment task, not proof of the rank statement.

## Checked DKSW transport and local-unit boundary (not a DKSW proof)

The current DKSW work has produced additional checked components, but no
standard-axiom proof of `ERHLiteratureInputs.DKSWDyadicUnits` and no change to
the main rank goal.

* The semantic and actual local-unit modules in `checks/DKSW/UnitConstruction/`
  build genuine $u=z/cz$ from a true ideal correction and prove its finite
  valuations, archimedean norms and smoothing congruences. A checked
  conditional assembly applies an explicit orbit-divisor identity and the
  $2^{n-2}$ final power to get the inverse-orbit reading. The required
  ideal, divisor and scaled-coefficient inputs all remain explicit.
* The Jacobi files in `checks/DKSW/ClassicalJacobi/` have a full named-source
  replay with sixteen standard-axiom reports, but no complete analytic or
  smoothing assembly of the general classical case. The specialized
  `HasUnitSubStar` endpoint does independently exclude rank-one $E^+$; that
  is not vacuity and not a proof for general $F=\mathbb Q$.
* The full-ray transport in `checks/DKSW/RayTransport/` was independently
  rebuilt: eight modules and 29 standard-axiom reports. It transports a
  genuine full $S=\emptyset$ idelic group-ring relation to smooth-principal
  divisors, preserving the same class in both scalar localizations. Its
  normalized annihilation and genuine full-dual away-two inputs remain open.
* The raw/split package in `checks/DKSW/DirectAnnihilation/` independently
  rebuilt three modules with 24 standard-axiom reports. Signed coefficients
  factor a raw word through $1+c$, and a fixed-place integral injection gives
  split/saturated full-ray zero. It does not prove the normalized word or
  the general nonsplit theorem.
* The analytic and stabilizer targets now build successfully. The eleven
  axiom reports in `checks/DKSW/AnalyticDictionary/Audit.log` are standard,
  including quotient reindexing, complete splitting and original-orbit
  coefficients. The adapter still consumes, not produces, the required unit.

The exact remaining DKSW boundary is therefore normalized global nonsplit
annihilation on the appropriate one-real-place module, genuine normalized
away-from-two input on the identical class, and literal quotient/analytic
assembly of an actual unit. Existing logs establish the bounded implications
only; no desired input is treated as proved because it has a matching type.
The original unconditional rank status remains **NOT YET**.

## Away-from-two duality and the normalized quotient assembly

The accepted away-from-two package in `checks/DKSW/AwayTwo/` now proves the
conditional implication from a genuine full-dual Fitting membership to the
literal `Away(2)` or two-power relation on the original, unlocalized divisor
ray classes. Its independent six-module replay has 26 standard-axiom reports.
The full-dual arithmetic input is still open: the retained
`DK13LayerStatement` carries an odd-prime stage assumption and is not a
standard-axiom producer for the required dyadic condition.

Separately, `checks/DKSW/UnitConstruction/QuotientCharacterSum.lean` and
`EndpointNormalizedAssembly.lean` now close the conditional analytic/quotient
assembly. Given the actual normalized ideal equations, their integral
coefficient law and genuine Dirichlet data, the latter produces a unit with
all four literal conclusions, including the exact profinite inverse-orbit
reading and direct smoothing congruence. Its three new axiom reports contain
only the standard three. This is a self-checked Lean development, not an
independent model review or a proof of `DKSWDyadicUnits`.

Hence the remaining work is not further transport boilerplate: construct the
normalized global class equations and the genuine full-dual Strong
Brumer--Stark membership. The general Jacobi classical case and the original
unconditional rank target are still open.

## Conditional one-fibre normalization; end of bounded DKSW directions

The final normalization component is independently checked in
`checks/DKSW/Normalization/`: a fresh compilation of
`RitterWeissArchJoinLayer` and two new modules gives 12 standard-axiom
reports. Given the raw fully marked Fitting member, it constructs an actual
normalized $\delta$ on the one-real-fibre cone with
$\delta\,2^{n-1}=\Theta$, and proves $(1-c)\delta=2\delta$ and the matching
$2^{n-2}$ identity for $n\ge2$. Its exponent comes from a disjoint covering
list of fibres, not by dividing integer coefficients or cancelling ideals.

This completes the assigned normalization component but not its raw Fitting
premise. Likewise the conditional away-from-two and literal unit assemblies
do not supply their global arithmetic inputs. The general nonsplit Ribet
membership and the genuine full-dual Strong Brumer–Stark membership remain
open. All 12 scoped directions of the long DKSW run were accepted; its
`solved` status refers to those bounded tasks, not to DKSW, ERH, or Elkies.
No restart is warranted just to reproduce these checked components.

## A real Generalized-Ribet producer, with the remaining module distinction

The renewed paper-3 attack has produced an actual new Ribet/Fitting component
in `checks/DKSW/GeneralRibet/`, independently rebuilt with eight standard-axiom
reports. Localized cuspidality and the auxiliary ordinary filtrations prove the
target's irreducibility. Thus `StabilizedIrreducibilityInput` is no longer an
independent requirement in the localized attachment, determinant and integral
Ribet-index chain.

The composed presentation proof yields the literal
`D.polynomial ∈ Fitt(D.selmer) ⊔ (X^D.order-1)` for arbitrary `p`, including
`2`, with the determinant-ideal equality rather than the desired membership
hidden in its input. The compact global `G`, auxiliary ordinary data,
`ConeArithmetic` H5/Euler/Hecke data and cusp congruence remain real input.
The module is `Sel.minusAct`, not automatically the fully marked Ritter–Weiss
cone, so this does not yet prove `KernelWordDivisibility` or DKSW.

## Target-free auxiliary interpolation for integral Ribet indices

A second new route in `checks/DKSW/AuxiliaryRibet/` uses the already present
`StabilizedAuxiliaryInput.attachment`. Its input has only auxiliary Hida
representations, not the target representation. Frobenius interpolation
produces the target locally, and cusp/ordinary arguments give its needed
properties. This removes the separate global/ordinary/irreducibility wrappers
from the determinant and integral-index routes. On the actual cyclic cone,
`ideal_eq_of_cone_cusps_auxiliary` proves the literal determinant-theta ideal
equality from `ConeArithmetic`, nonunit-fibre `tameCusps`, and the auxiliary
package, using the exact `integralIndexOfCone_cusp` conversion.

The upstream attachment source and both route files were independently
rebuilt; all six standard-axiom reports pass. The Hida auxiliary point,
cofinal cusp data and `ConeArithmetic` still remain to be constructed. This
does not identify `D.selmer` with the fully marked cone, prove full-dual
membership, or produce the unit required by DKSW.

## A complete literal DKSW unit theorem on split and saturated layers

The current run has produced the first complete restricted endpoint theorem:
`checks/DKSW/SplitSaturated/SaturatedDyadicUnits.lean` proves the original
`DKSWDyadicUnits (P.E s) b` at a completely split depleted dyadic place and,
as a corollary, whenever `2^b ∣ P.q₁ s`. All seven principal axiom reports
were independently replayed and are standard.

Split constancy plus the zero trivial-character sum forces the smoothed
coefficients to vanish on the finite quotient. The signed-label quotient
covers both sheets, while labels without a lift vanish by the existing
lemma. The genuine Dirichlet/integrality producers therefore give zero
Euler readings for every complex character. Taking `u=1` proves all four
properties; no Fitting, away-from-two, or normalized class equation is needed.

This is restricted mathematics, not a solution for nonsplit layers. Once
split constancy fails there is no such coefficient-zero argument. General
Ribet, full-dual and general classical obligations remain open.

## A real GL2 filtration matrix from DKSW Lemma 3.12

In `checks/DKSW/Lemma312/`, a new theorem constructs an actual
$GL_2(K)$-conjugation $M^{-1} A M$ to a lower-triangular matrix with diagonal
entries $u$ and $c-u$, from the quadratic minimal polynomial and its root in
an arbitrary commutative coefficient algebra. The proof has the cyclic-basis
and determinant-unit constraints explicitly checked; there are no
irreducibility, invertibility-of-$d$, or field hypotheses on $K$. Repeated-root
cases are therefore included. Independent replay reports exactly the
standard foundational axioms.

This is a meaningful local ordinary-filtration component. It does not create
Hida–Wiles families, fully marked Fitting membership, full-dual input or the
final DKSW unit. Earlier duplicated cusp-irreducibility work was excluded from
the claimed contribution.

## Selected-prime normalized divisor construction

The revised bridge in `checks/DKSW/NormalizedBridge/` proves
`DKSW.NormalizedBridge.exists_unit_of_h10_integral_normalization`.
From a genuine selected-prime equation (10), its integral normalization,
complete splitting and the same original Dirichlet data, it produces all four
literal unit conclusions. The selected ideal is constructed by a true
ideal/divisor equivalence with divisor `single P 1`; `P ∉ T` comes from the
original `p ≠ q`. The refined divisor identity is derived from `(1-c)δ`,
rather than assumed. The integral coefficient relation is needed only on
realized layer labels, not on arbitrary ambient labels.

Thirteen bridge declarations plus the full-signature recheck were independently
compiled with standard axioms. The remaining selected-prime global h10 and
its normalization, fully marked Fitting membership and genuine full-dual
membership remain separate inputs. This does not prove the universal DKSW
endpoint or the main paper's global arithmetic.

## Classical Jacobi finite sums and the sawtooth boundary

Three accepted files in `checks/DKSW/ClassicalJacobi/` supply classical
analytic content rather than another endpoint wrapper. With an odd Dirichlet
character and $c$ coprime to $N$, they transform the finite Jacobi `floorDiff`
sum into an exact $2(c-\chi(c)^{-1})$ Bernoulli sum, using oddness and a
coprime residue reindexing. They also prove the unit-circle conditional
logarithm limit by Dirichlet's test and Abel's theorem, and derive the
sawtooth limit $\pi(1/2-a)$ for $0<a<1$ with the correct slit-plane branch.
All 13 independently rebuilt principal declarations are standard-axiom only.

The next necessary analytic step is to identify `sinZeta a 1` with this
conditional limit. Dirichlet-Artin normalization, depleted/smoothing factors,
and the final $T$-congruence remain unproved. This does not yet settle the
general classical case or DKSW.

## One-real covariant Fitting annihilation on the full dyadic dual

The new `NormalizedDualTransport` component proves three additional results
while preserving the two accepted direct one-real transports. It expands
finite-support group-ring action without a private `Fintype` instance and,
from real one-real/empty-finite-set annihilation, proves the corresponding
minus-character and bounded full-ray dual zeros over $\mathbb Z_2$. The
five principal axiom reports (new three and retained two) are standard.

This is a genuine normalized annihilation route with no odd-prime guard and
no DK13 full-dual premise. It leaves the covariant Fitting member explicitly
as input. The next real theorem must connect the earlier fully marked
normalized cone to this one-real, empty-finite-set cone by correct
finite-place deletion and Euler factors. There is no proof yet of nonsplit
Fitting, full-dual Strong Brumer–Stark, or `DKSWDyadicUnits`.

## Automatic saturated DKSW units through stage $s+4$

`checks/DKSW/PhysicalSaturation/` now proves $2^{s+4}\mid P.q_1s$ from the
actual parameter divisibility $18480\mid q_0$ and the definition
$q_1(s)=q_0\cdot 3^{\log_3s+5}2^s$. Thus the complete literal
`DKSWDyadicUnits (P.E s) b` is proved for every physical layer with
$b\le s+4$, not only the previous automatically covered $b\le s+1$.
The older `two_pow_dvd_q₁` definition was directly inspected as well. Four
new declarations and their independent axiom checks all use only standard
foundational axioms.

This is a real expansion of solved physical cases. It does not manufacture
Fitting membership, full-dual input, or a general nonsplit argument; a layer
that is not saturated must have $s+4<b$, and deeper/nonsplit work remains.

## Dirichlet zero values and the Jacobi/Euler dictionary

The new classical module proves seven additional results in
`checks/DKSW/ClassicalJacobi/ClassicalDirichletZero.lean`. Given the explicit
sawtooth hypothesis `hsin`, it evaluates the odd Hurwitz functional equation
at $s=1$, proves the odd-periodic and odd-Dirichlet formula
$L(Φ,0)=-(∑_a Φ(a)\,\mathrm{val}(a))/N$, and obtains the Jacobi dictionary
$∑χ(a)\,\mathrm{floorDiff}(c,a/N)=-2(c-χ(c)^{-1})L(χ,0)$.
Zero residue and the constant sum are handled by oddness, so no invalid
endpoint substitution occurs. It also proves changeLevel preserves oddness and
derives the precise depleted Euler product from the actual
`DirichletCharacter.LFunction_changeLevel` at zero. The independent replay
contains eight prior and seven new standard-axiom declarations.

This narrows the classical requirement to the actual sinZeta continuation
`hsin`, not another purported Bernoulli proof. Artin comparison and the
ultimate smoothing congruence remain open.

## The actual sinZeta continuation closes the classical dictionary

`DirichletAbel.lean` now proves $\sinZeta(a,1)=\pi(1/2-a)$ for every real
$0<a<1$. Abel summation by parts rewrites the natural partial sums into a
sum controlled by a uniform $O(i^{-2})$ majorant. Weight variation is bounded
using the mean value theorem; Tannery dominated convergence supplies right
continuity. For $\sigma>1$, comparison with Mathlib's absolutely convergent
`sinZeta` representation identifies the Abel sum, and at $\sigma=1$ analytic
continuity plus uniqueness of limits yields the boundary value. No
unconditional endpoint `HasSum` is claimed.

The accompanying join eliminates `hsin` unconditionally. For an odd Dirichlet
character it proves the Bernoulli formula and the Jacobi dictionary
$∑χ(a)\,\mathrm{floorDiff}(c,a/N)=-2(c-χ(c)^{-1})L(χ,0)$. The independent replay
of six modules has 27 standard-axiom reports. Artin comparison, last smoothing
congruence, fully marked Fitting and full-dual Strong Brumer–Stark are
separate unfinished inputs.
