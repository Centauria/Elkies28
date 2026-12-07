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

After the lower-bound and F_2 checks, a check of the exact goal by another model was
redundant with the seven accepted assessments and no result was used to close entry
#1. At that earlier checkpoint the remaining searches were stopped. Later work was
resumed with new finite matrix and source evidence, and the current bounded run is
explicitly limited to checking that evidence and the exact missing interface.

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

## Later formal-draft collection

The scoped run `smx33yab0` has now been integrated. Seven standalone modules and all
remaining input obligations are indexed in `formal/README.md`. The coordinator's
reproduction command `python3 research/elkies28-rank/checks/verify_draft_collection.py`
compiled 245 named theorems/lemmas, checked their axioms, tested exact curve equality
and cross-file interfaces, and independently rechecked the finite matrix. Logs and
statement review are `checks/FormalDraftCollection.log` and
`checks/FormalDraftReview.md`. Four submissions were accepted **as draft components**;
the failed height-pairing experiment was excluded. This adds formal infrastructure but
no unconditional upper bound, so the gate and the original `NOT YET` result are
unchanged.

## Finite matrix checkpoint and the remaining upper-bound gap

The KSW finite relation computation has now been completed and independently replayed;
see `checks/FullMatrix/README.md`. All 149,155 retained inputs passed exact maximal-order
principal-ideal HNF checks. Their actual degree-one valuations reconstruct the stored
integer relation matrix row by row. The 307 deleted empty columns have smallest underlying
prime 504817, safely above the Belabas threshold 200440. Of 92,638 retained degree-one
columns, 92,618 have independent matrix rank calculations (Sage/M4RI and an independently
compiled M4RI program). PLUQ and two independently checked 20-vector right-kernel
certificates give nullity 20. Full logs, exact matrix hashes, principal-ideal timings and
fresh standard-library verification are in that directory.

Consequently the earlier conditional assembly is now fully instantiated at the finite
level. Under Dedekind GRH for K28 and all its unramified quadratic extensions, BDF
small-ideal generation plus the safe deletion certificate gives
`dim_F2 Cl(K28)[2] = 20`; Brumer–Kramer then gives mathematical rank at most 28, hence
rank exactly 28 using the checked lower bound. The directed interval and all twelve bad
primes were replayed; m3, m6, m7 and m8 were also independently reviewed before being
accepted in their limited scopes. See `checks/Review-smx3a2pac.md`.

This is not unconditional GRH, and it is not an exact Lean upper bound. The reported
totally-real ERH theorem has the correct scope for the unramified quadratic class
extensions, including the infinite places, but its complete mathematics and formal proof
were not independently audited. The static 8,120-module audit finds three External
literature axioms, has not built its pinned Lean 4.36 project, and cannot satisfy this
problem's no-extra-axiom requirement. No Elkies modular-symbol value was obtained for
the alternative Tate-2 route either.

The exact remaining Lean gap is therefore more than the now-computed numbers. The actual
Mordell–Weil/2-descent, Brumer–Kramer, class-field/BDF and required ERH inputs, together
with their connection to the explicit elliptic curve and class field, still need legitimate
proofs in the target's permitted axioms. The accepted `rank_elkies28_of_kswNumericData`
adapter exposes, rather than discharges, those hypotheses. In `smx3bzhe3`, only the
bounded Lean-interface report was accepted; the other two ended without reports. Its
interface has been independently recompiled and uses real ClassGroup objects while
retaining every substantive input explicitly.

A further coordinator contribution now supplies one genuine part of that interface.
`formal/DescentToSelmer.lean` proves the generic finite-generation rank bound and the
concrete inequality `finrank ℤ W.Point ≤ finrank (ZMod 2) (Additive (W.selmerGroupA R S))`
under the displayed local conditions. The map and finite-index quotient computation are
derived from Stoll's actual `μ`, `ker_μ_eq` and `range_μ_le_selmerGroupA`; the subgroup's
square-trivial module instance is constructed explicitly. The unchanged original
lower-bound module was rebuilt in 34.36 seconds and the 137-line new module compiled in
2.78 seconds. Both core theorems have only the three standard axioms. See
`checks/DescentReview.md` and the Lean check on ledger entry 61. This closes one descent
component; it does not identify that closed Kummer approximation with every mathematical
Selmer input to Brumer–Kramer or finish `Selmer ≤ g+8`, K28 identification or `g≤20`.

A further bounded review run `smx3doidv` is checking that new module, its mathematical
scope and clean-build/type integration. No final proof, axiom budget relaxation, upstream
sorry use or `native_decide` shortcut is claimed. Ledger entries 54, 56, 58 and 61 are
recorded; the gate still reports `NOT YET: the goal #1 is open`.

## Original-model normalization

The original Elkies curve has `a₁=a₃=1`, so it does not itself satisfy the previous
normal-form hypothesis. This is proved in `checks/NormalFormTransport.lean`. The paper
trail does not hide that limitation or silently apply Stoll's μ to a different curve.
`formal/NormalDescent.lean` constructs the explicit normal-form model
`e28Normal = toCharNeTwoNF • elkies28`, uses its canonical finite bad-prime set and
local conditions, and transports integer finrank across
`Affine.Point.equivVariableChange`. Both the normalization and the rank preservation
have been compiled.

The new `rank_elkies28_le_normalSelmer` therefore bounds the original point group's
integer finrank by the F2-dimension of the closed Kummer approximation of the normalized
curve on its finite bad-prime set. It compiled in 2.12 seconds and again uses only
`propext`, `Classical.choice` and `Quot.sound`. What is not computed is that dimension,
the full correspondence with the KSW Selmer group and the `g+8` count, the K28/division
field identification, or the Lean class-group 2-rank. Receipts are
`checks/NormalDescent.log` and ledger entry 64.

The independent receipt audit of `smx3doidv/m2` found the original lower-bound and
matrix receipts consistent, but did not perform the missing line-by-line or mathematical
scope reviews of that new module. It was accompanied by explicit packaging limitations.
The original lower-bound axiom stdout has now been retained, and full validated CSR,
columns, relations, valuations and right-kernel payloads are in
`checks/FullMatrix/data`, with fresh immutable hashes in `Payload.sha256`. These steps
receipt the previous finite computations but do not convert them into a final Lean
upper bound or eliminate external ERH dependencies. The exact goal remains open.

## Normal-form Selmer to BK and K28: subsequent compiled components

This campaign completed the requested decomposition, while **the original rank equality
remains NOT YET**. The nine new ledger claims 69, 71, 74, 76, 79, 82, 85, 88 and 91 are
proofs of scoped components, not nine independent routes to an unconditional upper bound.
The final gate still reads `NOT YET: the goal #1 is open`.

### What is now proved in Lean

1. **K28 and total reality.** `formal/K28Cubic.lean` supplies the concrete cubic number
   field. `formal/TotalRealK28.lean` proves `NumberField.IsTotallyReal K28Cubic.K`:
   three distinct real roots give three distinct complex embeddings using
   `AdjoinRoot.lift`; since the embedding count is the cubic degree, these exhaust all
   complex embeddings. Conjugation invariance then proves the required reality theorem.
2. **The normalized curve identifies the cubic field.** `formal/K28NormalBridge.lean`
   proves the exact normal-form coefficients, proves that Mathlib's genuine
   `twoTorsionPolynomial.toPoly` is `4*cubicX`, and checks the genuine linear
   substitutions in both directions. It derives irreducibility and the minimal-polynomial
   relation. The map `AdjoinRoot cubicX ≃ₐ[ℚ] K28Cubic.K` is obtained from
   `x=(1-3β)/4`, with `β=(1-4x)/3` proving surjectivity and field injectivity.
   Raw KSW polynomial roots are reached by the existing exact translation too. This
   addresses the actual curve-field bridge, not just two unrelated cubic polynomials
   having the same discriminant or local reduction data.
3. **Class-group and conditional adapter.** `formal/FieldTransport.lean` transports the
   F2 dimension of ordinary ideal class-group 2-torsion across a ring equivalence.
   `formal/K28NormalClassAdapter.lean` applies this directly to the recovered curve-field
   equivalence. `formal/UpperGapUnified.lean` resolves the real duplicate-`elkies28`
   import clash by using one pinned curve, with its interface text otherwise unchanged.
   `formal/K28SelmerAdapter.lean` then supplies the compiled normal-form descent bound,
   the concrete K28 field and the actual `NormalSel` carrier. Conditioned on `hgen`,
   `hA`, `hk` and `bk`, the conclusion is the desired rank equality. These are explicit
   hypotheses, not discharged arithmetic facts.
4. **Units and exact-sequence algebra.** `formal/UnitsSquareClasses.lean` proves for a
   totally real cubic field that the integral-unit square quotient has order
   `2^(rank K+1)` and F2 dimension `rank K+1`; at K28 the values are 8 and 3. It uses the
   already formal two-element torsion classification, `Units.finrank_eq` and
   `ModN.natCard_modN`, without selecting fundamental units. `formal/BKClosedSelmer.lean`
   adds the S-unit-square injection and turns the existing sequence inequality into an
   exact cardinality product, with dimension lower bounds and negative controls.
5. **Intermediate polynomial models.** `formal/NormalFieldModels.lean` also independently
   verifies the earlier GP candidate: `q(4X)=64*f_normal` and, pointwise in every
   characteristic-zero field, `q(1-3t)=-27*hQ(t)`. Its concrete K28 root statement is
   consistent with the direct `cubicX` bridge; no polynomial was asserted equal by name.

### Why the generic exact sequence does not finish BK

The exact sequence for a generic closed S-integral group has both an S-unit-square
contribution and an S-INTEGER class-group contribution. It proves a lower bound as well
as the previous upper bound; constant rearrangement cannot replace these by BK's `g+8`.
Its negative control is specific to that generic object and is **not** called a counterexample
for Elkies' `NormalSel`. A proof of `dim NormalSel ≤ g+8` still needs the elliptic/Kummer
local-image dictionary, the two-covering/ideal dictionary, or an equivalent complete
Brumer–Kramer argument. The generic S-unit formula must not be substituted for this.

### Verification performed

- `TotalRealK28.lean`: independent copied rebuild 2.25 seconds; formal rebuild 2.17
  seconds, with ten principal axiom reports in the original audit.
- `K28NormalBridge.lean`: recovered artifact rebuilt independently in 2.73 seconds and
  formally in 2.70 seconds. Twenty principal outputs have only the standard three axioms.
- The unified m1 reproduction, including the intentional duplicate-import failure and
  the byte-level interface comparison, completed in 10.37 seconds; 17 declarations pass.
- The m3 exact-sequence modules rebuilt in 6.60 seconds. Unit squares rebuilt in 2.64
  seconds and then formally in 2.70 seconds. The class/cubic adapter uses only standard
  axioms and rebuilt in 1.97 seconds independently, then about two seconds formally.
- `checks/K28ModuleAudit.lean` imports the shared modules in one environment and checks
  27 principal K28, reality, curve-polynomial, class/rank-adapter, exact-sequence and unit
  declarations. Every reported axiom set is a subset of `propext`, `Classical.choice`
  and `Quot.sound`. The combined import build exited 0 in 1.87 seconds.
- The six older reviewed K28/unit/BK/exact-sequence/closed-Selmer artifacts are also now
  persistent source modules, with separate `.log` and `.time` receipt files under
  `checks/`. Build commands and scoped module descriptions appear in `formal/README.md`.

### Exact remaining gaps

1. The sharp BK inequality for the actual `NormalSel`, or a dimension-preserving
   correspondence to canonical `Sel₂(E/ℚ)`, including all relevant local analysis.
2. Legal proof/import of factor-base generation, the ideal relations and the mod-2 rank
   certificate. If generation uses quadratic Dedekind GRH, that hypothesis must remain.
   The independently recomputed finite matrix does not alone prove generation.
3. Consequently the unconditional upper bound, exact `rank_elkies28` and `OMA.solution`
   are still not obtained. No official exact-target submission was attempted because
   there is no complete candidate; no unconditional `bnfcertify`, extra literature axioms,
   nonstandard `native_decide` shortcut or `sorry` was used.

The KSW Proposition 3.1 text and Brumer–Kramer Prop. 7.1 were read in the retained
sources. A new zbMATH Open query on 2026-11-30 located the primary Duke paper: Armand
Brumer and Kenneth Kramer, *The rank of elliptic curves*, Duke Math. J. 44, 715–743
(1977), Zbl 0376.14011, DOI `10.1215/S0012-7094-77-04431-3`. It verifies the bibliographic
reference; the paper's cohomological argument was not thereby formalized or claimed.
The zbMATH query used `ti:"The rank of elliptic curves" au:Brumer` and returned exactly
one document. No LMFDB query was used for these Lean proofs.

## Norm-restricted finite descent and the corrected next gap

A further concrete advance is the norm-square restriction, developed after the numerical
size encounters showed the full closed S-integral object is not the correct Selmer target.
`formal/KummerNorm.lean` proves the exact norm identity `N(Cx-X)=f(x)` from the companion
matrix and characteristic polynomial, rather than quoting an embedding enumeration.
Stoll's corresponding Kummer representative consequently has a norm-square class. This is
proved, rather than saying that a norm-square restriction should exist.

`formal/NormRestricted.lean` intersects that kernel with Stoll's closed Selmer group and
proves the Kummer range inclusion, finiteness under the stated class/unit conditions and
an F2 module structure. Most importantly, the rank proof still uses the exact kernel
`2Point`; the new norm filter does not silently discard Stoll's injectivity. In the Elkies
instantiation `formal/NormE28.lean`, this gives
```
finrank ℤ elkies28.Point ≤ dimNormSel,
28 ≤ dimNormSel,
finrank ℤ elkies28.Point = 28   if  dimNormSel ≤ 28.
```
The first two inequalities are proved. The conditional equality does not create a numerical
upper bound. The finite restricted space is not claimed to be canonical `Sel₂(E/ℚ)` just
because it has the necessary norm-square condition. Precisely the local Kummer images and
norm-kernel/class dimension computations now enter as the next obligations.

This addresses a real structural obstruction: trying to obtain `g+8` on the full field-
theoretic closed object is not a valid plan once its S-unit and localized class contributions
are taken into account. It does not remove the GRH/factor-base gap or turn the GP count of
26 primes into a Lean certificate. A useful further objective is now to compute this finite
restricted space properly and establish the genuine local 2-Selmer subgroup, rather than keep
reusing the former overcomplete adapter.

## Norm boundary and localized class-rank computation

Three further checked components are now persistent:

* `formal/NormSquareSplitting.lean` proves the odd-degree scalar-square and norm
  facts. Under separately stated standard S-unit and splitting inputs, the
  candidate norm-kernel dimension is `26+2+1-(12+1)=16`, not 8.
* `formal/LocalRankMatrix.lean` proves common-kernel rank-nullity and the
  12-by-26 nonempty block-sum rank/kernel computation (rank 12, nullity 14).
* The recovered unreported m5 `formal/NormBoundary.lean` proves the strict
  inclusion of `NormRestrictedSelmer` in the closed group, using the constant
  class `-1`; it proves the exact cardinality factorization by the actual norm
  image and retains the exact doubling Kummer kernel. All 22 checked main and
  imported-chain axiom reports are standard.

The conditional closed-model formula becomes `16+g_S` only after the separate
S-unit/norm/factor interfaces are supplied; it still needs `g_S≤12`.  A new
finite localization calculation tested that possibility against the actual KSW
relation payload.  See `checks/LocalizedClass/README.md` for all data and
scripts.  Of the 92,638 retained degree-one columns, only 17 lie above the bad
rational primes.  Removing them gives a 149,155-by-92,621 matrix.  A small
17-by-20 dual computation predicts nullity 15, and direct M4RI elimination
independently gives rank 92,606, nullity 15.  All 15 new right-kernel vectors
were verified against all 149,155 rows by M4RI and fresh Python.

For the 20 primes above the nine small bad rational primes (including the three
residue-degree-two primes handled by `(p)=p1*p2`), the same quadratic Dedekind
GRH generation input and exact principal-ideal identities therefore imply
`g_S0≤15`.  The payload does not locate any prime above the three remaining
large bad rational primes.  Their unramified primes disappear modulo 2 by
`(p)=r^2*u`, leaving exactly three large ramified prime classes as the missing
class-group data.  They must cut three independent dimensions in the localized
presentation for this route to yield `g_S≤12`.  No such vectors or rank proof
have been found.  A bounded repeated-root probe yielded verified local
valuations `[1,0]` but still left 76-, 83-, and 152-digit residual norms.

Thus the current norm route does not reach 28 from the existing matrix alone;
`31` is a conditional candidate after the other missing algebraic interfaces,
not a numerical Selmer theorem.  The new precise obligation is the three
large-ramified-prime class certificate or a genuine local-Kummer alternative.
No statement here proves `g_S=12`, erases the GRH/generation input, produces an
unconditional upper bound, or changes the exact goal's `NOT YET` status.

## Scoped elimination-transcript contribution

The revised m2 submission was accepted after the initial universal
kernel-impossibility claim was rejected and withdrawn.  `formal/RankCert2.lean`
proves a stronger row-space witness rank certificate.  `formal/Transcript.lean`
proves its bitwise XOR and leading-column implementation sound by strong
induction over previous witness indices.  The generated 4.86 MB
`formal/PayloadTranscript.lean` checks six conditions with ordinary `decide`
and proves the scoped `128≤rank` for the actual first 128 CSR source rows.
Persistent compilation took 50.16 s and 9.55 GB maximum RSS; all 18 principal,
intermediate and generated-condition axiom reports are standard.

The 1024/4096-step certificates were regenerated and independently verified by
scripts, not by Lean.  The source masks of all 128 kernel-certified rows were
compared directly with the original CSR, and the final theorem was applied to
a concrete matrix carrying exactly those rows.  The submitted duplicate-lead
counterexample was corrected: it initially broke XOR consistency first, while
the persistent test now appends a complete old valid witness and reaches
`FAIL repeated lead 0`.  Full reproduction and all caveats appear in
`checks/RankTranscript/README.md`.

No full 92,618 rank certificate is obtained.  The accepted engineering
conclusion is limited to the predicted impracticality of this particular
greedy sparse-elimination transcript at that scale; other pivoting strategies,
symbolic witnesses and structural proofs are not ruled out.  The Ultramath run's
`solved` label means the bounded directions have been processed, not that the
exact Elkies rank target or any numerical upper bound has been proved.

## Exact derivative-relation no-go for three independent large-prime classes

The new `smx441els/m6` component changes the proposed localized-class route.
For the actual maximal-order K28 model, an independently repeated HNF
calculation proves

$$(h'(\theta))=J_{\rm small}\,r_1r_2r_3,$$

with every prime ideal of `J_small` supported inside `S0`.  See
`checks/DerivativeRelation/README.md`.  The member's GP script re-created all
local valuations and full principal-ideal HNF; its separate integer script
verified the discriminant/index and repeated-root arithmetic.  The
coordinator's second, differently structured GP certificate checked
`isprime`, selected the unique `e=2` ideal directly, verified local derivative
valuations `1,0`, and independently compared HNF and norms.

This is an exact GRH-free principal-ideal relation, not an extrapolation.  On
passing to the actual `Cl(O_K,S0)/2 Cl(O_K,S0)`, every factor of `J_small`
disappears.  Therefore `[r1]+[r2]+[r3]=0` there, and the three actual large
ramified prime classes cannot be F2-independent.  The same relation holds in
every further class-group quotient.  `formal/DerivativeRelationNoGo.lean`
proves the abstract `(1,1,1)` non-independence lemma with only standard
axioms; it does **not** claim to formalize the field's ideal computation.

Thus the previously identified requirement of three independent actual class
vectors is refuted.  This provides no new `g_S` upper bound: no two-element
independence or individual nonvanishing is computed, and candidate `31` is
not thereby improved to `29` or `28`.  Nor does it disprove a stronger
presentation-level approach: lifts of these classes in an incomplete
presentation may sum into an unknown relation kernel.  Their rank in that
presentation is not the same as the rank of their actual class images.

The exact remaining alternatives are a real local-Kummer restriction, a
new invariant of the actual localized quotient, or a rigorous analysis of the
presentation kernel.  Together with the unfinished S-unit/factor bridge,
GRH generation and full arithmetic imports, this keeps the main target open.

## Localized-class interface, local residual checks, and a real BK countermodel

Three further `smx441els` components have been independently reviewed and
accepted in their actual scopes.

`formal/LocalizedClassInterface.lean` supplies the missing generic
presentation-level algebra.  Ordinary factor-base generation descends through
the surjective extended class homomorphism whenever omitted generators die
under localization; retained generators do not have to generate the ordinary
class group separately.  Integral relations restrict and descend without row
completeness.  Numerical interfaces yield the appropriate *conditional*
`g_S≤15`, and `g_S≤12` if an actual new localized matrix B with three extra
verified relations and rank at least 92609 is ever supplied.  Its f=2 and
`(p)=r^2*u` reductions match the prime-decomposition arguments above.  All ten
principal and two consumer declarations have standard axioms only.  No B,
hB, rank increase, GRH generation or actual K28 class label has been created.
See `checks/LocalizedClassInterface/README.md`.

`checks/LocalNormResidual/README.md` independently evaluates a more useful
local alternative.  At 3, 5, 7, 11, 13 and infinity, the norm matrices use
`sum f_v a_v` and the residue-square characters.  Their exact total dimensions
are:
`ambient=27`, `norm-rank=11`, `norm-kernel=16`, `Kummer image=8`, residual
quotient `K/W=8`.  Each place has an explicit point in the norm-square kernel
but outside the old Kummer image.  Eight selected original parity rows are
shown to be equivalent to all old checks on the norm kernels, using both an
RREF process and an independent exhaustive-span verifier.  The source payload
is retained alongside the producer and verifier.

A compiled generic theorem in `formal/LocalNormRank.lean` then says that, if a
candidate V has dim≤31, a known 28-dimensional U lies in the residual common
kernel, and the actual evaluation of those checks has rank≥3 on V, then U is
exactly that common kernel.  Its two declarations compile with standard axioms.
**No such global V, compatible local-coordinate map or global rank-3 witness
is known.**  The old rank 10 of known points in local coordinates cannot
provide it: the new residual checks already vanish on those points.  The
2-adic place, other bad places and the actual factor/S-unit bridge are still
outside this local computation.  This sharpens the remaining alternative
rather than proving a numerical upper bound.

`checks/BKCountermodel/README.md` tests the broader model compatibility itself.
For the real elliptic curve `E:y²=x³-x-1`, GP proves/verifies the -23 cubic
field, signature `(1,1)`, certified class number 1 (`bnfcertify=1`), inert 2,
splitting `(x+13)²(x+20)` at 23, trivial torsion, global minimal model, additive
reduction at 2, and I1 at 23.  Therefore its canonical BK bound is
`g+u+n=0+1+0=1`.  But the ordinary factor-level closed S-unit group has
dimension `1+3+1=5`, while the cubic scalar map makes its norm image exactly
the 3-dimensional rational T-unit closed group.  The ordinary norm-restricted
closed group thus has dimension 2, or exact formula
`d_nr=u(E)+g_S+Σ(n_p−1)`.
This is a real counterexample to universally identifying that model with
canonical Sel₂ or applying BK to it directly.

It does not refute Elkies28, candidate `16+g_S`, or a possible actual proof of
`g_S≤12`.  Nor does the derivative relation's no-go against three actual
independent large-prime classes exclude presentation-level lifts.  The
narrowest currently open alternative is recorded in ledger #156: supply a true
global candidate of dimension≤31 plus a rank-3 residual local restriction on
its extra candidate directions, or replace that with another controlling
invariant.  Main GRH, generation, H2 and full Lean-arithmetic obligations remain
unchanged.

## Recovered actual factor/unit bridge and a 15,520-row kernel certificate

Two members ended without submitting, but left substantial artifacts.  They
were inspected independently rather than accepted from board summaries.

For m1's factor/norm work, `FactorNormBridge.lean` proves that the actual
unique-factor projection intertwines algebraic norms, preserves the
norm-restricted membership predicate, and is bijective.
`FactorNormDimension.lean` turns this into an actual F2-linear equivalence and
`dimNormSel=dimFactorNormSel`, followed by the point-rank bound in this ordinary
factor object.  `NormUnitClassExact.lean` proves an exact bijection between the
restricted class-map kernel and the norm kernel on S-unit square classes.
`FactorUnitClassBound.lean` also has an ordinary integral-closure weakening,
which is not conflated with the localized S-integer class group.

A material defect was found in the unreported `FactorUnitDimension`: its
localized proof had a failed rewrite and `sorryAx`.  This artifact was not
accepted unchanged.  Adding an explicit `change` to convert the generic
`NormUnitClass` cardinal statement into the actual factor subgroup repaired it
without changing hypotheses or adding an axiom.  All seven relevant modules
now rebuild with 21 principal axiom reports containing only the standard three.
In particular the final `finrank_factorNormRestricted_le_localized` and the
E28 dimension bound are clean.  The coordinator's `NormUnitLocalized.lean`
adds, under explicit `hU : dimE28UnitSquare=29` and normalized
`him : 13 ≤ dimUnitNormRange`, the true
`dimNormSel≤16+classTorsionRank2 (T.integer ...)` statement on the actual
factor's localized integral closure.  See `checks/FactorNorm/README.md`.

These are real interface advances, not numerical computation.  The 29
unit-space dimension and 13 norm images are still premises, not established
arithmetic facts.  Actual base-set 12, factor-primes 26, and exact transport
from the ordinary K28 class-matrix data remain open and now appear as ledger
#160.  No final `g_S≤12`, upper rank 28 or `OMA.solution` follows from this
bridge alone.

The other recovered set of artifacts concerns the finite rank certificate.
`formal/SparseRowCert.lean` formalizes sparse literal `(lead,support)` rows.
`checks/SparseRowCert/README.md` preserves the full data, deterministic
producer/checker and timings.  An independent replay confirms all 15,520 rows
(and complete coverage of all distinct leading columns) against the actual CSR.
All five Lean files were regenerated byte-identically and rebuilt serially.
`PayloadSparseFinal.lean` then proves rank at least **15,520**, with all
main/consumer axioms standard.  A concrete matrix containing precisely those
rows successfully consumes the theorem.  Peak RSS in one decidable phase is
14.9 million KiB; further such stages must not be concurrent here.

This improves the earlier 128-step instance and saturates the sparse original-
leading-column subset, but the required full matrix rank 92,618 is still not
certified.  It does not prove factor-base generation or any numerical
Mordell–Weil bound.  The subsequent bounded run `smx456h43` is directed at
the newly exposed unit dimensions, norm images and exact ring/class transport
rather than repeating this certificate work.

## Exact conditional closing adapter

`formal/NormUnitClosingAdapter.lean`, supplied by `smx456h43/m2`, is now an
independently rebuilt exact closing interface around these residual data.  If
`hU : dimE28UnitSquare=29`, `him : 13≤dimUnitNormRange`, and
`hg : classTorsionRank2 (T.integer (AdjoinRoot e28Factor))≤12`, then it proves
both `dimNormSel=28` and the original pinned
`Module.finrank ℤ elkies28.Point=28`.  `hg` is literally the localized
FactorPrimesAbove integer ring, not the ordinary integral-closure group.

It also records the sharp consistency constraint: hU and him plus the existing
28-dimensional lower bound imply `12≤g_S`, and when hg is additionally assumed,
force `g_S=12`.  This is a consequence of the premises, not a standalone
class-rank computation.  All seven principal and two explicitly expanded
consumer axioms are standard; their timings are 2.60s and 2.16s.  The printed
consumer retains every hypothesis.  See `checks/NormUnitClosing/README.md`.

No hU, him or hg has been manufactured, so this is not an unconditional
`OMA.solution`.  Actual proofs of those inputs, their transport from K28 matrix
data, GRH generation and the full relation/rank imports remain outstanding.
Ledger entries #165–#167 record the conditional adapter; #160 remains open.

## Scalar norm-image injection: him is reduced to the base cardinality

`formal/ScalarNormImage.lean`, from the same run's m4, supplies more than a
norm-image argument of convenience.  It constructs actual square-class maps
from base bad-prime S-units to the literal FactorPrimesAbove units.  Unit
membership is proved by the base-place map and `valuation_algebraMap_eq`, not
by a numeric set count.  For the cubic factor, `N(c)=c³`, hence

```
unitNormClass ∘ scalarSquareClassMap = baseUnitSquareToModPow.
```

Because the last map is the already proved injective S-unit-square map into the
closed group, this construction gives a genuine injection of base unit square
classes into the actual norm range, and a corresponding F2 finrank inequality.
`ScalarNormConsumer.lean` applies it directly to `NormUnitLocalized`.

`finrank_baseUnitSquare` also really computes the dimension 13 from the S-unit
rank formula, `NumberField.Units.rank ℚ=0`, the exact {±1} torsion cardinal, and
the premise `badPrimes.ncard=12`.  Consequently it proves
`13 ≤ dimUnitNormRange` **with only that cardinality left as input**, not also
needing the upstairs 26-place count for this map.  All nine main and two
consumer axiom reports are standard (5.82s/2.37s), and evidence is collected
in `checks/ScalarNorm/README.md`.

hU=29, hcard=12 and hg≤12 remain explicit independent requirements for rank 28.
The upstairs-26-place classification is still relevant to hU; hg's factor ring/
class transport and GRH/factor-base generation remain separate.  The scalar
step is now recorded as #168–#170, and the master gate remains open.

## The base set is proved, hU is reduced to 26, and only two data inputs remain

`formal/PrattCertificates.lean` now genuinely proves the two large discriminant
factors P1 and P2 prime.  A generated tree of 19 Lucas/Pratt nodes
uses recursively known prime factors of `p-1`, their exact product, an explicit
root `a`, and checks `a^(p-1)=1` and `a^((p-1)/q)≠1` in `ZMod p` for every
actual prime divisor.  The factor-product certificates use `norm_num`, modular
powers use `reduce_mod_char`, and Mathlib's real `lucas_primality` is applied
 only to its proven divisors through `mem_of_prime_dvd_prod`.  PARI merely
 discovers the dictionary of roots and factors.  This yields a kernel theorem
 `prime_dvd_ΔZ` without the previous two primality hypotheses.  All seven
 principal Pratt axiom reports are standard.

`formal/BadPrimePlaces.lean` uses `Rat.HeightOneSpectrum.primesEquiv` and
`valuation_equiv_padicValuation` to identify a natural integer's unit
valuation with its `natGenerator` non-divisibility.  Combining this with
`ElkiesBadPrimes.mem_badPrimes_iff` gives an equivalence from the literal
normalized bad-prime set to the explicit 12-prime subtype of `Nat.Primes`, the
prime divisors of `2*ΔZ`.  Hence `Set.ncard badPrimes=12` and `.Finite` are
proved, not a list of numerals without a place correspondence.  This closes
the base `ncard=12` part of #121; the prime-above and ordinary-ring parts stay open.  `formal/HimClosed.lean` then proves the
actual `13≤dimUnitNormRange` without any cardinality premise.  Nine place
and three closing axiom reports match the same standard allowed set.

The unit-space component from m5 proves characteristic-zero S-unit two-torsion
is exactly `{±1}` and, through the exact finite cardinal formula for S-unit
square classes,

$$\dim_{\mathbb F_2}U_S=\operatorname{finrank}_{\mathbb Z}(S\text{-units})+
 \#S+1.$$

Using `factorIntegersRingEquiv_K28`, the actual normalized factor's ordinary
unit rank is 2 (K28 is totally real cubic).  The proved statement is
`dimE28UnitSquare=29` exactly when the literal `FactorPrimesAbove` cardinality
is 26.  The two place-set formats `under` fibres and ideal `primesOver` are
proved disjoint union formulas, but the numerical sum 26 is not inferred.
All five unit-space modules were rebuilt, with 30 main declarations having
only standard axioms; see `checks/UnitSpace/` and `checks/UnitSpace/checks/all-axioms.log`.

Finally, coordinator-written `formal/NormUnitFullAdapter.lean` combines the
unconditionally proved him with hU from the unit formula.  Its two numerical
inputs are **exactly only** (i) `T.ncard=26` and (ii)
`classTorsionRank2 (T.integer ...)≤12`.  Under them it proves the original
`Module.finrank ℤ elkies28.Point=28`.  It contains no extra hidden
hcard/him/B/canonical-Selmer hypothesis.  It builds in 2.43s with standard
axioms.  The full remaining arithmetic objective is now ledger #184 (a wording
typo in #182 was retracted); no OMA candidate can be submitted until these
two inputs and the full supporting local-generation requirements are supplied.
See `checks/NormUnitFull/README.md`, `checks/BadPrimePlaces/` and
`checks/UnitSpace/`.

## Full-boundary audit and a genuine rank-one criterion

The m3 scope audit adds direct original-goal consumers in both fibre formats:
a literal ideal `primesOver` sum or an under-fibre sum equal to 26, together
with actual localized `classTorsionRank2(T.integer ...)≤12`.  Fourteen current
boundary modules were independently rebuilt in about 44.9 s; the normalized
axiom ledger lists 87 clean reports.  The coordinator recounted all 87 blocks
and rebuilt the final two consumers in 3.14 s.  The localized-class-rank alias is correctly recognized by rfl rather than assumed.  No individual base-prime
decomposition is proved by this audit.  In particular the first expected
certificate is `2`-adic count two, and the last is P2 count two; GP splitting
is not upgraded to Lean alphabet soup.  The audit also explicitly keeps the
fact that $g=20$ needs the additional elliptic BK inequality, not just old
hgen/hA/hk.  Details and logs are in `checks/RemainingTwoInputs/`.

A more substantive new closing lever comes from m4's
`formal/LocalNormRankOne.lean`.  Its actual `normMu` and `kummerImage`
satisfy `finrank_F2 kummerImage = finrank_Z E_normal.Point`, proved via the
exact doubling kernel and the trivial rational 2-torsion after normalization.
Consequently the map from arbitrary point indices is not a dummy rank range.
In dimNormSel≤29, if a genuine nonzero F2 functional φ on NormSel kills that
whole Kummer image, then the image is at most 28-dimensional: having dimension
29 or more within φ.ker would make the kernel the entire candidate and force
φ=0.  Point rank is transported back through the explicit variable change.
Its specialization uses literal 26 plus hg≤13 on the same localized integer
ring, and an equality form carries hlower explicitly.  All nine outputs are
axiom-clean after replay, including the newly rebuilt two-torsion support.

This changes the local alternative from artificial rank-three counting to a
single genuine global Kummer-killing functional.  It does not itself produce
one: the existing norm-map and out-of-S valuation functionals already vanish on
the intended subgroup and cannot be the nonzero witness.  A proposed first
task is globalization of p=3 selected H row 0 into actual NormSel, with an
explicit nonzero witness and ∀P φ(normMu P)=0.  The data aspect 26 and the
localized rank≤13 remain independent inputs, as does dimNormSel≤29 for other
choices.  The direct hg≤12 route and this separate rank-one possibility are
now ledger #184 and #191, respectively.  Source and scope receipts are in
`checks/LocalNormRankOne/README.md`.

## The finite no-go, and the first real prime-fibre certificate

A separate localized-class report supplies a lean-and-GF2 proof that the literal
17-by-20 dual matrix has rank five (determinant-one minor + exact repetition
factorization).  Hence its nullspace is 15, as is the dimension of the associated
quotient model.  Every further quotient of a 15-dimensional F2 space by
`span{x,y,z}`, with x+y+z=0, has dimension at least 13.  All 340 entries and
these numbers were independently checked.  Applying this to actual class groups
requires exact ordinary presentation and the actual small-localization/ramified
transport: under the additional external elliptic Brumer–Kramer lower bound,
ordinary presentation exactness follows from `twoRank_eq_card_sub_rank_iff`.
The derivative relation gives W's dimension ≤2, hence final gS=15−dim W≥13.
**That exact conditional situation leaves no g_S≤12**, but does not determine
dim W, and neither proves unconditional gS≥13 nor gS≤13.  The first pending
input is still ordinary exactness (GRH generation plus the separate elliptic BK
input), followed by exact small-localization transport.  Full scope is in
`checks/LocalizedClassNoGo/README.md`.

The ramified-span dimension-before-zeroes issue is resolved by
`formal/RamifiedLocalNormScope.lean`: if x+y+z=0 and all three are nonzero,
their span is exactly 2 (pairwise unequal is automatic).  This does **not**
prove any actual ramified image nonzero.  Its local norm no-go explicitly stops
another false shortcut: integrality of `N(α)=±p` at all relevant places is
possible (using an e=f=1 completion, local unit norms, q=p's ramified
uniformizer and the real embedding), so local norm congruence alone cannot
prove non-principality.  This is very different from rho_i being zero in the
localized modulo-two class quotient.  The three class-nonvanishing assertions
remain unresolved.  The integral Dfield factorization and local split coverage
were recomputed; the field discriminant and splitting ideals themselves stay
external until separately formalized.  `checks/RamifiedLocalNormScope/README.md`
contains the scope.

The actual lower-bound certificate is strengthened by
`formal/Cert28Saturation.lean`.  It exhibits a literal independent 28-point
family on the pinned curve whose lattice is saturated mod 2: no outside R has
R+R in that lattice.  The proof preserves integral independence and the precise
double-index submodule intersection through local additive characters and the
exact variable change; it does not invoke numerical height pairings.  This is
stronger data than merely knowing 28≤finrank but remains specific to that
constructed lattice, not an upper bound for all Mordell–Weil points.
`checks/Cert28Saturation/` has the complete replay.

Finally, the first actual splitting certificate is
`K28PrimeThree.card_primesOver_three`: K28 has exactly three primes above 3.
A general conductor/different bound divides the exponent by the derivative's
norm; the explicit 3-by-3 derivative multiplication matrix gives its value as
4A³+27C², which is not divisible by 3.  Normalized-factor enumeration and
pairwise distinctness, together with Kummer–Dedekind, prove distinctness and
exhaustion rather than merely counting roots.
`PrimeThreeLiteral.card_underFiber_eq_K28_span_natGenerator` handles every
literal under-fibre naturally via the actual factor ring equivalence and
canonical base-integer/rational ideal comparison.  Consequently the first term in
the real 26-place calculation, `card_underFiber_v3bad`, is proven to be 3.
This is not all of T.ncard 26: next is p=2, then p=5,..., P2, and separately
localized hg≤12.  Both modules independently build all twelve principal axiom
expressions using only the standard three.  Scope is in `checks/PrimeThree/README.md`.

`smx45zphn` ends with six accepted scoped directions, including a real finite
prime-fibre and a correct rank-one Kummer-killing criterion, not with the main
theorem.  The current next open task #206 is to compute the p=2 fibre and the
other ten fibres, complete actual localized hg≤12, or obtain dimNormSel≤29 and
a nonzero Kummer-killing functional.

## Subsequent bounded directions

A new `smx471lbj` run studies this precise remaining finite content using the
proved p=3 derivative/normalized-factor/transports as a template, not the GP
certificate as a theorem.  Its separately assigned work concerns the dyadic 2
(and timely caution with mod-2 ramification), 5, 7, 11, 13, the three large
repeated-root primes, controlled aggregation into ncard 26, a genuine big-ramified
span dimension or exact ray-class nonvanishing, and a real global
Kummer-killing functional.  The rank-one theorem requires a witness φ with
φ(v)≠0 on the actual NormSel plus a proof that φ kills every actual normMu
point; no local JSON or synthetic dimension model supplies it automatically.
Other bits are only useful if they pin down a specified base fibre, a ray-class
functional or a localized class bound with no hidden ordinary/localized swap.

## Exhaustive twelve-fibre transport and the remaining eleven certificates

`BadPrimeFibreSum.lean` proves `badPrimesEquivList`: the literal normalized
bad-prime set is equivalent to the twelve named rational-prime subtype.  The
under-fibre sum consequently becomes twelve individually audited terms via
`Fintype.sum_equiv` and the no-duplicate Finset-to-list sum.  No duplicated
or omitted rational place is hidden in the index enumeration.

The p=3 term is not a new input: `badPlace_three_eq_v3bad` identifies it with
the prior place and yields count 3.  Every remaining literal fibre is related to
ordinary K28 `primesOver (span p)` by `fibreCard_badPlace_eq_K28_span`, using
ideal transport and proved base-int/rational/LiesOver compatibility.

The completion theorem then states precisely: if all eleven remaining K28
certificates have cardinal 2 (and the only separately proved p=3 value is 3), the
sum is `2+3+3+9*2=26` and `FactorPrimesAbove.ncard = 26`.  These other eleven
certificates, the genuine localized hg≤12, GRH generation and the final OMA
solution are still open.  In particular the list expansion and ideal map do not
magically prove any one of them.  Independent compilation took 3.68s and all
nine axiom reports have only the standard three; `checks/PrimeFibreSum/` holds
all sources, dependency hashes and scope.

## Updated ledger boundary

Ledger is now through #209.  New finite advances #192–#199 are the conditional
15-quotient obstruction and exact span-dimension/nonlocal-norm boundary; #200–
#202 certify the true pinned-family mod-two saturation; #203–#205 prove the
first actual prime-fibre cardinal at p=3 and uniform transport.  Overall target
#1 and next numerical certificate #206 remain open.  The claim to have six
solved directions only records those bounded components being independently
verified, not that the exact goal is settled.

## Latest completed prime-fibre and localized-input boundary

All twelve actual K28 bad-prime fibres are now proved in Lean, including the
wild dyadic exception via ideal norm/membership rather than an invalid
monogenic Kummer--Dedekind argument. The aggregation in
`BadPrimeFibreProgress.lean` therefore proves the actual
`FactorPrimesAbove.ncard = 26`. This yields hU=29, the actual norm/unit bound
`dimNormSel <= 16+g_S`, and the compatibility lower bound `g_S >= 12`.
Only standard Lean axioms occur in the principal checks.

The original goal is still NOT YET: no `g_S <= 12`, nor the alternative
`g_S <= 13` plus a genuine nonzero global Kummer-killing functional, has been
proved. Thus no `OMA.solution` or unconditional exact upper bound is claimed.
The generic normalized-derivative valuation module compiles, but it does not
supply the missing all-point kill identity. Full source paths, independently
rebuilt logs and source hashes are collected in
`checks/PrimeFibreProgress/`; the main goal ledger remains open.

## Real-sign closure and the sharp remaining class gap

The current modules `formal/RealKummerKill.lean` and
`formal/RealSignClosure.lean` complete the formerly missing nonzero functional
on actual `NormSel`. Its derivative-class witness is nonzero, and the paired
real signs at the middle and largest roots kill `normMu P` for every normalized
point, including infinity. Both modules and an importing consumer compiled,
with only `propext`, `Classical.choice` and `Quot.sound`; see
`checks/RealSignClosure/`.

This additionally proves `29 <= dimNormSel` and `13 <= g_S` on the genuine
localized `T.integer`. Therefore the former direct `g_S <= 12` alternative is
refuted. The original equality follows in Lean from `g_S <= 13`, and any finish
by the present route must establish the sharp equality `g_S = 13`. The exact
conditional adapters are `rank_elkies28_le_28_of_localized_class13` and
`rank_elkies28_eq_28_of_localized_class13`; they retain that numeric premise.

The scoped two-character submission in `.ultramath/smx49f8oy/m1` was replayed
and accepted as external exact computation with big evaluations `110` and
`101`. It does not remove GRH small-generation or import the class/Artin data
into Lean; the conditional `g_S <= 13` is still not established
unconditionally. See `checks/ClassCharacterDimTwo/README.md` for the replay,
including the unperformed complete GP-table regeneration. The original target,
ledger gate and `OMA.solution` status remain NOT YET: no unconditional declaration of the
original exact equality was written.

## Scoped generation and LMFDB survey

The coordinator separately examined KSW's complete paper and queried the
official LMFDB MCP mirror for the exact K28 field and pinned Elkies curve. No
immediately usable unconditional generation theorem or ready-made certificate
for `g_S <= 13` was found. KSW's replayable relation certificate still needs
GRH small-ideal generation; the unconditional Minkowski bound is about
`1.231e68`, not a practical certificate here. Both exact LMFDB searches returned
zero rows, and the mirror's largest cubic discriminant is only about
`1.495e79`. See `checks/ClassGenerationSurvey/` for SQL, exact scope and primary
sources. This is a bounded negative survey, not a universal nonexistence
claim or completed proof. The ongoing separate constructive/certificate work
must close one of the four explicitly listed gaps before more class-side Lean
formalization is justified.

## Scoped DKSW tensor-to-integral checkpoint

The accepted `smx4q9ome/m1` component proves an exact coefficient fact missing
from the previous tensor discussion: for every additive commutative group,

$$1\otimes q=0\ \text{in}\ \mathbb Z_2\otimes_{\mathbb Z}Q
\quad\Longleftrightarrow\quad
\exists m,\ 2\nmid m,\ m q=0.$$

The corresponding statement with $2$ inverted gives a power-of-two
annihilator; both relations together imply $q=0$. Four independently rebuilt
Lean modules apply this to the accepted full-ring minus-class correction and
the unchanged smooth-divisor ray class. All 15 principal axiom reports contain
only the standard three; see `checks/DKSW/IntegralKernelResult.md` and
`IntegralKernel.replay.log`.

These are conditional algebraic interfaces, **not** a source DKSW annihilation,
a produced unit, ERH, or any improvement of the original unconditional rank
bound. The actual $S_2$ ray-class/module transport, normalized
$\Theta/2^{n-1}$, Fitting input, away-from-two tensor relation and separate
$n=1$ classical case remain open. The literal-layer direction ended without an
accepted solution: only four general action identities replayed; its
`layerPlacesAbove` draft did not compile at that earlier checkpoint because
the compatible 4.36 layer closure had not been built. See
`checks/DKSW/LayerInstantiationBoundary.md`. Thus the master result and ledger
gate are unchanged.

## Completed Lean 4.36 literal-layer adapter

That **toolchain-only** boundary is now closed. With the exact Lean 4.36.0
executable and pinned dependencies, the selected two real targets completed
30,200 Lake jobs and all 467 required internal modules were built. The literal
`.check` command was not sufficient as a proof: after this base build, the
adapter still needed repair of its native subtype tower, `G` notation
collision, section-binder shadowing and `smoothUnits` namespace ambiguity.

The repaired and retained file `checks/DKSW/Lean36/DyadicLayerInstantiation.lean`
now elaborates with the intended actual `layerPlacesAbove`, conjugation and
`New.BrumerStark.smoothUnits`. Five principal hT/smooth-unit/congruence/
`StablePrimes` declarations and seven helper declarations all have standard
axioms only. `checks/DKSW/Lean36/replay.sh` rebuilds them and also verifies the
actual compiler path inside `lake env`.

This is real progress on ledger #282, but no step beyond that literal layer
interface: normalized Theta/Fitting, S2 ray-class transportation, Away(2),
unit construction, Euler reading, n=1 and the main Elkies goal are still open.
The subagents expired without an accepted solution; `ultramath_resume` only
accepts VM-restart interruptions, not ordinary deadline expiry. No downstream
claim rests on pretending otherwise. The global theorem status remains
**NOT YET**.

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

## R49–R55 ledger integration

Seven conditional or locally specialized DKSW components, R49–R55, are now indexed in
`checks/DKSW/R49R55Ledger.md` and ledger entry 356. Their frozen Lean 4.36
rebuilds cover actual base-changed Selmer Fitting membership, degree-one
Jacobi-layer local orders, a general-E smoothing unit and Euler correction,
selected-prime Away(2), a literal Ext/torsion presentation dual, finite-chain
deletion and residual replacement, and a genuine Selmer-to-full-ray-dual
projection. Ledger entries 357 and 358 record the retained compiler receipts
and the mathematical-scope review. The supported source reports use only
`propext`, `Classical.choice` and `Quot.sound`; named retained caches are not
presented as recursive upstream verification.

These do not discharge each other's remaining inputs. The R49 covariant member
has a different orientation and cyclic base change from R55's raw-Selmer
normalized premise. R54 supplies a residual replacement, not the fully marked
deletion. R50/R51 establish their displayed unit/local formulas, not a general
Brumer–Stark endpoint. `ConeArithmetic`, cofinal cusp and ordinary-family
inputs, fully marked arithmetic production, the normalized lift and the
remaining classical case stay explicit. The original goal's gate still reports
`NOT YET: the goal #1 is open`.

## Selected dyadic Nabla–Ribet Fitting assembly

The accepted Step 3 component in `checks/DKSW/SelectedNabla` now proves a
conditional same-module Fitting equality on the literal dyadic `markedEmpty`
Nabla. The generalized-Ribet input constructs a genuine surjection, and its
ordinary readings produce the inclusion into the span of the same inverse
Stickelberger representative; the matching analytic comparison upgrades that
inclusion to equality. It does not assume the source inclusion or replace the
module by an arbitrary presentation. The four adopted modules were frozen and
independently rebuilt in 358.106 seconds, with 12 standard-only axiom reports.
N/kappa, Artin/local, ordinary, analytic and presentation data remain real
inputs. This settles a conditional Step 3 assembly, not the auxiliary-family
production, component-ring conversion, one-real normalization, unit endpoint,
classical base case, or the rank goal.

## Actual dyadic-square Ribet index component

`checks/DKSW/DyadicActualIndex` now supplies `ofSquare`, constructing a genuine
`IntegralRibetIndex` on the literal dyadic Ritter–Weiss `localGlobalSquare`.
The accepted proof uses the actual class-number comparison, real residual
kernel bases and matrix transport, supported-order contraction and tame Hecke
tests, rather than a renamed `ConeArithmetic` assumption. The frozen rebuild
passed in 860.577 seconds with 15 standard-only axiom reports, recorded as
ledger entry 362 and checks 363–364.

The component leaves hθ, hS2, local-compatible classes, bases/matrix identity,
ray level, theta readings and Hecke data as inputs. Its previously failing
applications are not included. It does not prove a Hida/cusp family,
determinant/Fitting equality, normalized unit or the original rank goal. Two
separate new directions continue the remaining general-F Artin/depletion and
CM-subfield norm/normalization obstacles. The original goal remains open.

## Signed-minus Frobenius coinduction

The coefficient component in `checks/DKSW/CoefficientTransport` now constructs
an actual linear equivalence between algebra-linear and coefficient-linear
duals on the same arbitrary module. Both inverse laws and naturality under
presentation precomposition are proved without assuming that module free.
For the genuine signed-minus quotient `O[G]/(1+c)`, it builds the explicit
identity-coset trace and sign-normalized inverse-coset dual basis, including
the needed identity special case. No inversion of two is used. All four
modules were rebuilt independently in 279.139 seconds with 15 standard-only
axiom reports, recorded as ledger entry 365 and checks 366–367. This completes
a specific coefficient gap; actual CM presentation and raw/minus Selmer
comparison remain unproved, as do general DKSW and rank.

## Relative norm and classical-subfield valuation descent

`checks/DKSW/NormDescent` proves a real finite-place norm formula for relative
algebra norms: normalized valuation is the fibre product with exact inertia
exponents. The proof identifies alternative completion structures by
continuity, invokes the pinned local norm and semilocal product, and does not
assume split or unramified primes. This yields the logarithmic formula needed
by subsequent character sums.

It is applied to m6's actual rational-cyclotomic smoothing unit: on any CM
intermediate field, the descended norm preserves unit absolute values, exact
inertia-weighted valuations and off-$p$ units. The surviving analytic prefix
is nonzero exactly when $c\ne1$. The frozen replay used 428.761 seconds, with
11 standard-only axiom reports, recorded as ledger entry 368 and checks
369–370.

This is not full classical Brumer–Stark. The inflated roster/conductor equation,
smoothing congruence after norm and integral absorption of constants remain
unproved. The newly targeted general-F Artin/depletion agent ended without a
validated solution, so that obstacle also remains open.

## Conditional integral-to-normalized Away(2) bridge

`checks/DKSW/NormalizedInterface` now transports a still-unproduced integral
raw-Selmer Fitting member to R55's literal `minusGroupRing (Localization.Away 2)`
premise, through actual full-ray duality to tensor zero, via R52 to selected
`haw`, and through quotient uniqueness to the normalized one-real `hfit`. This
is genuinely stronger than a p-adic member and correctly drops no divisor.
The replay took 1018.596 seconds, with 21 standard-only axiom reports; ledger
entry 371 and checks 372–373 record its verification. The integral raw
Fitting producer, original finite reverse deletion, ordinary/Hida facts and
final analytic unit remain missing. The run's `solved` marker is for these
scoped components, not for general DKSW or the original rank goal.

## General-F character pullback and depletion

`checks/DKSW/GeneralFComparison` now identifies a genuine residue-projection
character on the actual Ribet layer quotient with no original surjectivity
premise. Its pullback is restriction of the rational cyclotomic character to
the maximal real base, and its oddness follows the same condition. Smoothing
places acquire the exact inertia-degree powers $1-χ(q)^f q^f$, while the
literal dyadic depletion is the full finite fibre. The simplification of that
product to one is only established under an explicit all-ramified inertia
premise.

The actual module and expanded inspector compiled successfully, producing 16
new standard-only axiom reports (32 with the unchanged dependency) and seven
expanded signatures; ledger entry 374 and checks 375–376. The earlier local
utility source `GeneralFComparison.lean` is byte-identical to the retained
one. The original orbit sum is rewritten by these literal characters with all
factors retained. General Artin induction and remaining character/unit cases
are still open; no general DKSW or classical endpoint follows.

## Smoothing congruence after relative norms

The general theorem in `checks/DKSW/NormCongruence` proves that if every place
above $v$ has $w(u-1)<1$, then the same holds at $v$ for $\Algebra.norm u - 1$,
with no split or unramified hypothesis. The proof uses finite Galois conjugate
products, transformed-place valuation, and the ramification-index exponent;
it does not equate $N(u-1)$ with $N(u)-1$.

Applied to m6's actual rational-cyclotomic unit, this adds the above-$q$
congruence to the earlier norm-descent conclusions simultaneously on each CM
intermediate field. Independent replay succeeded in 316.371 seconds, with five
standard-only axiom reports and five expanded signatures, recorded as ledger
entry 377 and checks 378–379. The character roster/conductor dictionary and
integral normalization remain unfinished; this is a bounded local theorem, not
classical Brumer–Stark or the original rank goal.

## Actual arithmetic fibres, BDF finite terms, and localized class compatibility (December 5)

**This section adds seven bounded compiled components, not a proof of the rank target.**
The independent Kimi queue `smxaszk7i` had eight assigned directions. Seven reports
were accepted only after independent source copying, semantic review, fresh Lean
4.36 compilation, source/artifact hashes and raw axiom checks. The remaining D1
factor-base producer is a separate report and is not counted here. No work was
accepted for the remote-owned `dim W = 2` direction, and no agent report was
promoted to a theorem merely because it claimed to compile.

1. `checks/BDFDyadicCertificate/` proves the complete 17-term contribution at
   $T=200440$ for the actual maximal-order prime `dyadicThetaPrime` exceeds
   $13/5$. It uses precise rational logarithm and square-root bounds and the
   BDF equation (14) shape, including strict norm-power cutoff. This is one
   prime's full contribution, not the other 18,283 numerical summands or the
   full $S(200440)>D(K)$ inequality. Fresh replay: two modules, 29 standard-only
   axiom reports; ledger #380, check #381.
2. `checks/K28SeventeenTransport/` constructs the actual prime decomposition
   $(17)=\mathfrak w^2\mathfrak u$, proves the normalized-factor fibre is
   exactly the two transported primes, and proves their ordinary and small-
   localized class/stabilizer relations. It supplies a complete 17-fibre, not
   ordinary generation. Fresh replay: three modules (including the two
   byte-identical canonical helpers), 27 standard-only reports; #382, #383.
3. `checks/K28QuadraticReflectedZeroFree/` proves $P(F,s)\ne0$ in the reflected
   strip $0<\Re s<1/32$ and confines pinned critical zeros to
   $1/32\le\Re\rho\le31/32$. It specializes to the actual quadratic K28
   Artin–Hecke and backward-dictionary ray characters. It does not prove the
   still-needed band $1/2<\Re s\le31/32$, GRH or BDF generation. One fresh
   module, six standard-only reports; #384, #385.
4. `checks/K28SmallDyadicFibre/` proves the two root-indexed maximal-order
   primes above 2 are distinct and exhaustive, with $\theta$ and $\theta+1$
   explicit membership predicates. The normalized-factor `Fin 2` family is
   injective, has range cardinal two, has literal `classGroupMk` transport
   and is killed by actual `extendedHom` to small-localized rings. This is
   two of the seventeen small class/decomposition inputs only. One fresh
   module, seven standard-only reports; #386, #387.
5. `checks/K28OrdinaryRelationSemantics/` supplies the genuine six-column
   ordinary-class relation semantics for the raw scalar rows 133645 and
   133646. In particular the 41 roots are explicitly mapped
   $r17\mapsto r32$, $r19\mapsto r0$, $r21\mapsto r9$, so the raw prime order
   is `[v32,v0,v9]`. Integral and mod-two independence and the quotient lift
   are proved, but neither surjectivity nor the reverse kernel inclusion.
   One fresh module, 16 standard-only reports; #388, #389.
6. `checks/K28BDFPrimePower/` uses the actual quadratic obstructor to produce
   its genuine modulus-one nonprincipal ray character and proves equality
   of the entire finite twisted and untwisted BDF prime-power sums below
   200440. The calculation retains every prime ideal above `n.minFac`,
   prime-power multiplicity, factor two, tent and square-root weights. The
   quadratic Weil/critical-line zero sum and the positive full $S-D$ remain
   missing. Two fresh modules, 12 standard-only reports (six declarations
   and their separate Audit reports); #390, #391.
7. `checks/K28LocalizationCompatibility/` proves the class-level residue
   deletion/reinsertion compatibility squares with `ClassGroup.extendedHom`,
   including the original-place set cast and a Consumer application to every
   literal `v.classGroupMk`. This does not identify the ordinary dual
   coordinates or complete a presentation. Two fresh modules, 20 standard-only
   reports; #392, #393.

All seven packages' canonical `replay.sh` runs exited 0, and their current
`SOURCE.sha256` and `Receipt.sha256` checks passed. The raw original logs and
canonical fresh logs are explicitly distinguished; adopted caches were not
rebuilt as new work.

### Integration limitation and exact open obligations

A joint consumer importing all seven new modules was attempted. The first
attempt was made before the last outputs existed and correctly failed with
an unknown module prefix; it was rerun only after every required olean was
present. That completed-input run failed while importing
`DedekindZetaZeroFree.Algebra.Matrices.DependentBlockDeterminant` because
`Matrix.det_blockDiagonal'` was already present from `LowerBoundLocal`. Removing
the extra old TauCeti cache did not change this known dependency conflict.
No library/dependency renaming was performed and no successful all-seven joint
import is claimed. The failed diagnostics and Consumer source are preserved at
`.scratch/elkies28-combined-audit/`. Each new package separately compiles and
passes its own axiom receipt.

The actual remaining work is still:

1. the complete ordinary `Fin 92638` factor-base class family, every actual
   principal relation, generation/surjectivity and reverse kernel inclusion;
2. the complete genuine small-localized rank computation $g_{S_0}=15$;
3. the separate remotely owned proof that $\dim W=2$;
4. BDF obstruction elimination, including the required analytic critical-line
   input and the exact complete inequality $S(200440)>D(K)$, not just its
   finite prime-power identity or one ideal's 17-term subcertificate.

In other words, the goal still lacks a proof of $g_S=13$ and $g_S\le13$.
No final `rank_elkies28` theorem is inferred from these bounded components.
The ledger gate remains `NOT YET: the goal #1 is open`.

## Raw factor-base columns 25--64: coordinator review of the unfinished member files

The last m3 run in `smxaszk7i` ended abandoned without a submitted solution.
No artificial verdict was issued for that member. Instead the coordinator
reviewed its complete unified 40-column segment and independently copied all
28 modules in its dependency closure into a fresh review directory.

The resulting persistent component is `checks/K28RawSegment25To64/`. Its main
family is literally
```lean
Elkies28.K28RawSegment25To64.rawSegment :
  Fin 40 → HeightOneSpectrum (𝓞 K28Cubic.K)
```
with zero-based raw columns 25--64. Every member is proved to lie over the
specified rational prime, to have the translated-root ideal-generating form,
absolute norm equal to that prime and inertia degree one. The raw and translated
polynomial evaluations and the exact sign convention are proved, not inferred
from a positionally sorted GP output.

The per-prime files construct complete fibres over 26 rational primes: nineteen
linear-plus-irreducible-quadratic splittings and seven completely split fibres,
namely 107, 131, 137, 211, 251, 269 and 271. They prove the ordinary scalar or
quadratic-complement class relations. The unified segment exports its retained
versions and the seven scalar rows 133647--133653. All forty source columns
and all seven row locations were separately compared with
`checks/FullMatrix/data/Columns.txt` and `RelationInteger.csr`.

Both the independent-copy replay and the canonical package replay completed with
28 exit-zero builds. The 229 raw axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`. The common helper, which lacked an
independent member success receipt, was freshly rebuilt rather than assumed
from its old olean. Only the accepted fixed-67 `K28PrimeThree` cache was
adopted, not rerun; the 1351 raw matrix modules were not rebuilt.

This is a **bounded 40-coordinate proof** (ledger #394, check #395). It supplies
neither the rest of `Fin 92638`, global zero-column deletion, ordinary
surjectivity and kernel exactness, BDF generation, small-localized rank nor
`g_S=13`. The gate still reports `NOT YET: the goal #1 is open`.
The checkpoint records a stalled bounded claim, not progress on the exact goal.

## Ordinary class-presentation transport (new complete-presentation campaign)

The new campaign targets the entire ordinary `Fin 92638` factor-base
class presentation, not merely another local prime sample. Its first accepted
supporting component is `checks/K28OrdinaryClassTransport` (ledger #396,
check #397). For an arbitrary genuine maximal-order prime family, the new
`ordinaryPi` is defined directly from actual `classGroupMk`. The accepted
normalized-factor ring equivalence sends corresponding prime classes to each
other and makes the two integral free-class maps have literally equal kernels.
The same actual equivalence transports simultaneous row relations and
mod-square generation in both directions.

For the literal `Fin 92638` and `Fin 149155` input types, row relations,
generation and integral row-module exactness are therefore proved equivalent
between the normalized-factor and maximal-order models. This does **not**
construct the full prime family, produce every raw row, prove ordinary
surjectivity, calculate a class number or prove integral saturation/exactness;
the exactness is only an equivalence between two open propositions. Likewise
it does not use or prove the remote `dim W=2` task.

The independently copied source and the persistent canonical package both
compiled under pinned Lean 4.36.0. All 19 raw axiom reports use only
`propext`, `Classical.choice` and `Quot.sound`. This object-normalization result
may be consumed by later global producers but must not be counted as closure
of ordinary generation or kernel exactness. The original rank gate remains
`NOT YET: the goal #1 is open`.

## Unconditional ordinary generation at the Minkowski cutoff

A further scoped component is now in `checks/OrdinaryMinkowskiGeneration`
(ledger #398, check #399). For every number field, it proves that the prime
ideals below strict floor-plus-one of the actual Minkowski bound generate the
ordinary class group. The proof uses the integral Minkowski representative and
leaves no GRH or `hgen` premise: a supporting prime divides that ideal, so its
absolute norm divides the ideal norm and is strictly below the integer cutoff.

For the genuine K28 maximal order, the component shows that all prime ideals
and their degree-one/prime-norm replacements have equal integral closures and
equal `F2Duality.twoSpan` at every cutoff. The latter equality retains the
entire doubled-class set on both sides and is not merely a subgroup-name
rewrite. Degree-two primes get a genuine inverse prime-norm cofactor; degree
three primes are principal. Therefore these degree-one primes at the huge
Minkowski cutoff generate the ordinary class group and its mod-square
quotient unconditionally.

This is a real global generation theorem, but **not** the desired retained
factor-base theorem. It does not reduce the cutoff to 200440, instantiate a
literal `Fin 92638` class family, produce every row or prove integral kernel
exactness. The small BDF critical-line/step and retained-range semantic cover
remain separate unproved obligations, as do lattice saturation and any odd
Sylow component needed for integral exactness.

The independent copy and the canonical package both compiled with exit code 0
under pinned Lean 4.36.0. All six raw `#print axioms` reports use only
`propext`, `Classical.choice` and `Quot.sound`. An initially erroneous Receipt
packaging step was rejected, corrected by hashing actual file paths, and then
passed by rerunning the canonical replay and `sha256sum -c`; no successful
receipt was inferred from a bare success string. The original goal gate is
unchanged: `NOT YET: the goal #1 is open`.

## Global producers and the remaining arithmetic inputs

The complete-presentation campaign now has three further checked semantic
components, but not yet the final ordinary generation/integral-kernel theorem.

`checks/K28PrincipalRelations` proves for any such principal fractional ideal
that its complete valuation vector gives an ordinary class relation; finite
explicit ideal factorizations produce the corresponding finite-row kernel
membership. For K28 it proves all nonzero `(a,b)` give nonzero raw elements and
that clearing denominators lands exactly on the previously accepted integral
`scaledRaw` principal ideal. The numerical CSR/count equalities for all
149155 rows are still needed. Two canonical modules, sixteen standard-only
axiom reports: ledger #400, check #401.

`checks/K28LiteralKernelCriterion` uses the literal `FullData.A`. If every raw
row is a genuine class relation and the class map is integrally surjective,
then exactness of the integral row relation module is equivalent to matching
the presented quotient cardinal with the true ordinary class number. Its
formal countermodel with `[2]` versus `[4]` has identical F2 matrices/ranks,
the same integral surjection, but opposite exactness verdicts. Thus even exact
F2 information cannot yield integral exactness by itself. Eleven copied/freshly
rebuilt modules, 42 standard-only reports: #402, #403.

`checks/K28OrdinaryRankBridge` connects the literal reduced `FullData.A` to
actual ordinary class maps. It gives surjectivity iff ordinary `twoSpan=top`,
and from actual all-row relations gets `finrank(range ordinaryPiModTwo)≤20`.
A separate proof still must establish generation to extend this range bound
to the full class group. Integral surjectivity plus integral exactness implies
the reduced kernel, not conversely. One module with an endpoint audit, 12
standard-only reports: #404, #405.

These are substantive global semantics, not the unresolved arithmetic class
number, integral surjection, all-row numerical equality, or final rank proof.
No remote `dim W=2` component is touched, and the main rank gate remains
`NOT YET: the goal #1 is open`.

## Actual complete retained prime family and exact column deletion

All eight directions of `smxb9nm13` have now been adjudicated. The eight
acceptances are bounded to their stated semantic tasks; a `solved` full board is
not a generation or kernel-exactness result. Three substantial data components
bring this phase beyond the previous bounded prime samples.

`checks/K28RetainedColumns` uses the literal signed matrix, not just parity
support. Kernel-checked every-entry certificates establish that `FullData.keep`
retains exactly those original columns with a nonzero integer entry. All actual
signed rows equal their retained rows zero-extended at exactly 307 dropped
columns. A typed dropped family and its inverse/complement certificates prove
zero-column exhaustiveness and cardinality 307, including the first boundary
41782→41783. Independent fresh compilation completed 164 modules with 187
standard-only axiom reports: ledger #406 and check #407.

`checks/K28OrdinaryPresentation` constructs the complete ordinary target family
```lean
Elkies28.K28OrdinaryPresentation.ordinaryPrime :
  Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K)
```
through literal `rawPrime (FullData.keep j)` and uses actual `classGroupMk` in
`ordinaryClass` and `ordinaryPi`. The generic constructors use explicit
Kummer–Dedekind, primality/conductor/root certificates and an independently
shared compact Lucas/Pratt layer for the 92,928 root-labelled original columns,
with the 17 special j columns constructed separately in the full order. The
original raw data range is proved by the finite tree. Six critical 41/59 cases
agree definitionally with the previously accepted actual ordinary classes.
A fresh full 816-module DAG replay succeeded with 297 standard-only axiom
reports: #408, #409. This is the complete retained data family, not a generation
or an integral-kernel theorem.

The independent alternate `checks/K28RawRoot92928` reproduces all original
r-labelled columns as maximal-order degree-one primes with raw-root semantics,
inertia degree one, exact norm and an actual class map. Its 377 fresh modules
and 1485 reports have only the permitted axioms: #410, #411. It makes no separate
claim about the 17 j-column exceptions or retained restriction; the two larger
components supply those explicitly instead.

This phase establishes the actual data needed to instantiate principal relation
and rank semantics. Pending still are genuine class relations for every raw row,
ordinary mod-square generation, a true class-number/presented-index comparison
and integral exactness. An attempted joint consumer initially exposed replay
root/cache choices and then the known old import-name conflict
`FractionalIdeal.toPrincipalIdeal_eq_one_iff` between TauCeti and
`LowerBoundLocal`. Successful separate imports retain that boundary explicitly;
no protected dependency was renamed or an additional hidden assumption allowed.
The next Kimi campaign `smxbzai3k` is assigned the remaining arithmetic tasks,
not another factor-base re-enumeration. The gate continues to report
`NOT YET: the goal #1 is open`.

## Compatible semantic environment for the produced ordinary family

`checks/K28OrdinarySemanticCompat` (ledger #412, check #413) validates the
common semantic layer needed downstream of the complete prime producer. Rather
than pretending two incompatible old modules can be imported together, it
re-elaborates the accepted generic rank/principal semantics in a compatible
namespace and proves genuinely produced-family statements. No protected
library or module is renamed.

The new declarations prove exact retained-index identities, equality of the
actual `ordinaryPi` and principal-relation `finitePi`, surjectivity of the actual
mod-two projection iff its ordinary `twoSpan` is top, and the corresponding
raw/general field-unit factorization-to-kernel rules. Given actual all-row
relations it proves `finrank` of the explicit range `≤20`; the class-cardinality
criterion still needs the independent integral surjection and all-row inputs.
The previously reported import collision is separately reproduced as an
expected nonzero diagnostic, not ignored or hidden.

The independent copied-source replay completed with the expected collision
probe and a real zero exit for the fresh compatibility module; all 25 reports
use only the standard three axioms. Full ordinary generation, the actual
149155-row class relations, true class number/integral saturation and final
kernel exactness remain distinct unfinished tasks in `smxbzai3k`.

## Strict analytic limitation of the BDF tent transform

The scoped negative report `checks/BDFTentObstruction` (ledger #414, check #415)
evaluates the literal BDF integral and proves its closed form, therefore also
establishing nonnegativity of its critical-line Fourier cosine weight. In
contrast, at $5/6+i\pi/\log 200440$, a point strictly in the known
$[1/32,31/32]$ zero-localization interval, its real transform is negative.
The proof uses the exact sign change $\cosh(q+i\pi)=-\cosh q$ and checks the
threshold with ordinary real logarithm bounds.

This is not a claimed zero of any L-function and not a counterexample to BDF's
generation mechanism: BDF still obtains nonnegative weights precisely on the
critical line. It rules out deriving such nonnegativity merely from the strip
localization, without critical-location information or another positive test.
Ordinary generation therefore still needs a real critical-line theorem, a
different tested positive transform, or a quantitative contribution estimate.
The independently replayed report has seven standard-only axiom reports and
introduces no new semantic premises. The overall rank goal stays open.

## BDF exact constants and filtered inertia coefficients

The accepted `checks/K28BDFCoefficients` package (ledger #416, check #417)
discharges analytic constants used by the threshold: Catalan's constant by an
alternating-sum bound, a certified discriminant/gamma bound, and the real-place
correction. Its definitions use the actual maximal-order field discriminant and
three real places, not an approximate external class group record.

For the prime-power terms the package proves the filtered inertia coefficient,
its scaled-log formula, nonnegative weighted summands and pointwise-to-total
lower-sum comparison. It preserves the `f ∣ e` restriction; a false uniform
first-power `3 log p` shortcut was identified and excluded. A second component
reindexes that coefficient as a filtered sum of natural degrees of the actual
`RingOfIntegers.monicFactorsMod` records, with finite-place injection and
surjection proved. This supplies a semantic handle for a later complete
splitting certificate.

Five freshly replayed modules, including the joint audit, produced 32
standard-only axiom reports. They do **not** yet analyze all 18,300 summands
or prove $S(200440)>D(K28)$; hence they do not generate the class group or
close the integer kernel criterion. Approximate external matching terms remain
supporting evidence, not new Lean facts.

## Analytic class-number rounding and a two-saturation alternative

The accepted `checks/K28AnalyticClassNumber` package (ledger #418, check #419)
converts an independently certified interval for residue times square-root of
the genuine field discriminant into the exact ordinary class number. Its main
facts include the actual-residue specialization
$\operatorname{Res}\zeta_K=4R_Kh_K/\sqrt D$, its exact division-free identity,
natural cardinality identification with `NumberField.classNumber`, and an exact
integer rounding theorem for
$4nR_K\le\operatorname{Res}\zeta_K\sqrt D<4(n+1)R_K$. Ten principal axiom
reports are standard-only, with a fresh `TotalRealK28` and 13 adopted maximal
cache hashes. There is no residue/regulator/verified-unit computation, hence no
class-number value yet and no shortcut from mod-two nullity.

Independently, `checks/K28FiniteIndexSaturation` (ledger #420, check #421)
proves an alternative literal exactness mechanism. Every vector whose reduction
lies in the existing `fullDataModTwoRelations` has an integral raw-relation lift
and is resolvable as `r+2z`. If every actual raw row is a class relation, every
actual kernel vector reduces into the raw F2 span, and all doubled coordinate
bases belong to the original relation lattice, then that lattice is exactly the
integer `ordinaryPi` kernel. No class number is needed here, but the crucial
one-sided kernel containment and the doubled-basis containment remain unproved.
Six standard-only reports confirm the criterion; no failed sparse/HNF/GP search
is imported as a proof.

## Exact scalar CSR closure and a bounded BDF cutoff exclusion

The accepted `checks/K28ScalarRelations` package proves the complete
family of 15515 scalar `b=0` CSR rows on the actual `ordinaryPi` from
`K28OrdinaryPresentation`. Its final formula states that every index
`i : Fin 149155` satisfying `133640 ≤ i.val` has
`ordinaryPi (FullData.A.row i) = 0`. The aggregate has 156 interval
producers, all 155 dispatch tests, the previously omitted six rows
148640–148645, and the six exceptional rows 2,3,5,17,19,48463. The
complete aggregate and repaired last group have been independently rebuilt
under the pinned Lean 4.36 setup; raw axiom reports are exactly
`propext`, `Classical.choice`, `Quot.sound`. Earlier group artifacts remain
explicitly adopted and separately hashed. The 157 source shard modules and
six exceptional-row source families are retained with source receipts.

Separately, `checks/K28BDFUnconditionalObstruction` proves the negative
statement for BDF's literal corollary 5.2. After moving its explicit archimedean
corrections to the left side, every cutoff `1<T≤2^34` has `S(T)<D(K28)`;
in particular `T=200440` is outside the applicability of this criterion.
This follows from the exact inertia multiplicity and Mertens bounds, not
an inferred positivity shortcut or a numerical axiom. It does not refute
BDF, its other test functions, or ordinary generation. The other 133640
non-scalar rows, actual generation, odd-primary/integral saturation, small
localized class dimension, and the final exact rank remain to be proved.
