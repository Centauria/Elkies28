# Formal draft collection

**Status: checked conditional components, not a proof or refutation of
`EllipticCurveRank.WeierstrassCurve.rank_elkies28`.** The unresolved input remains
`Module.finrank ℤ elkies28.Point ≤ 28`. No result here adds GRH or BSD as an axiom,
and no `OMA.solution` or `OMA.disproof` for the exact target was produced.

These are the seven persistent drop-ins from Ultramath `smx33yab0`. Members' failed
scratch experiments, including `m5/draft/HeightPairing.lean`, are not included in the
verification set.

| file | checked mathematical scope | substantial explicit inputs still required |
|---|---|---|
| `Elkies28TwoTorsion.lean` | 2-division polynomial/root equivalence and vanishing rational 2-primary torsion of the pinned model, using a mod-23 certificate and denominator descent | no rank bound; does not exclude odd torsion |
| `Elkies28F2HalfSaturation_M3.lean` | exact rank-17 17×18 `F₂` matrix, trivial kernel/right inverse, even-coefficient lemma, conditional half-saturation and integral independence | `HasLocalModTwoData` (or its 17-functional variant): the specialized sections and their local reduction coordinates are not formalized |
| `ClassCountIndexReduction.lean` | $2^g\le h$, $h<2^{22}\Rightarrow g\le21$, `ZMod 4` warning about valuations, double-annihilator criterion, $C/2C$ vs $C[2]$, class-unit algebra | actual $h<2^{22}$, factor-base generation and parity/descent inputs; no $L$-value computation |
| `m8-descent-parity-pairing.lean` | truncated-subtraction-safe parity chain, even dimension for nondegenerate alternating forms and for the radical codimension, $g\le21$ and pairing-value criteria | root-number parity, $r\le w$, Brumer–Kramer, identification with the Cassels–Tate radical, and an actual bound on $g$ |
| `regulator-index-det-scaling-m6.lean` | $\det(C^TGC)=(\det C)^2\det G$, regulator scaling by $|\det C|$, integral-index inequalities and Lagrange/class-unit assembly; explicit 2D/3D checks | the regulator/covolume and $|\det C|=[M:L]$ identifications in the intended number field; arithmetic/analytic bounds |
| `mod-two-descent-rank-bound-m2.lean` | rank from a mod-2 kernel condition, free-basis and split-family forms, geometry-independent curve API and sharpness examples | an actual finite Selmer quotient/dimension bound and a suitable basis or split point family |
| `elkies28-index-and-obligation-register-m4.lean` | discriminant and independent proof of no rational 2-torsion; explicit `Bounds`, `ParityData` and obligation register | `Bounds.upper` is exactly the original open upper bound and is not silently discharged |

## Cross-file integration

`../checks/verify_draft_collection.py` combines the unchanged source modules with the
pinned local `StatementAudit.lean` and checks actual applications, not just isolated
compilation. In particular it proves by `rfl` that both drafted curve models are the
pinned `elkies28`, supplies the proved torsion condition to m3's conditional saturation
API, supplies m8's arithmetic to m4's index, and passes m7's class-count consequence
into m8's pairing bundle. These integrations leave their geometry hypotheses explicit.

The same script compares every matrix entry with the existing JSON, text and GP data,
rebuilds it with the documented two-columns-per-prime layout, independently computes
its `F₂`-rank 17 and checks `M * S = I₁₇` in Python. The Lean proof independently
verifies this identity by kernel computation too.

## Reproduce

From the repository root:

```sh
python3 research/elkies28-rank/checks/verify_draft_collection.py
```

This writes `../checks/FormalDraftCollection.log` only on a full pass. On 2026-11-30,
with Lean 4.33.1 and the installed Mathlib, the run exited 0 in about 30 seconds,
compiled every theorem in the seven files, and generated axiom checks for **245 named
theorems/lemmas**. Every declaration depends only on a subset of `propext`,
`Classical.choice` and `Quot.sound`. The command rejects `sorry`, `admit`, added
`axiom`, `native_decide`, `opaque` and use of upstream `mordell_weil` in the source's
non-comment code.

Individual modules are also standalone:

```sh
lean research/elkies28-rank/formal/m8-descent-parity-pairing.lean
```

The local audit is not the official submission checker. Cross-file integration is
performed on exact concatenated source copies because several draft filenames are not
ordinary Lean module identifiers; this limitation does not affect their direct
standalone compilation, but the files have not been reorganized into a Lake library.


## Subsequent descent modules (coordinator)

`DescentToSelmer.lean` proves the generic finite-generation kernel-to-ModN rank bound and, under the stated local conditions, the concrete bound from `finrank ℤ W.Point` to the F2-dimension of Stoll's actual `W.selmerGroupA R S`. It imports the unchanged `LowerBoundLocal.lean`.

`NormalDescent.lean` applies this to the original Elkies model using the explicit canonical normalization `toCharNeTwoNF`. The original model has `a₁=a₃=1`, whereas `IsCharNeTwoNF` requires `a₁=a₃=0`; this is checked explicitly in `checks/NormalFormTransport.lean`, including the existence of a normal-form change and the rank equality from `Affine.Point.equivVariableChange`. The resulting theorem is named `rank_elkies28_le_normalSelmer` and bounds the original point rank by the dimension of the normal-form curve's **closed Kummer/Selmer approximation on its finite bad-prime set**. The discriminant/integrality conditions, factor class-group finiteness and factor units' finite generation are discharged using the existing lower-bound development.

Both core theorems in the parent module and the normalization theorem print exactly the standard three axioms. The respective module builds took 2.78 and 2.12 seconds. Sources and receipts are `checks/DescentToSelmer.log`, `checks/NormalDescent.log`, and `checks/NormalFormTransport.lean`.

These results do **not** compute that dimension numerically, identify it with the canonical global `Sel₂(E)` used by Brumer–Kramer, prove the `Selmer ≤ Cl(K28)+8` estimate, identify the constructed K28 with the curve's cubic 2-division subfield, or show its class-group 2-rank is at most 20. The matrix and conditional class-field result is recorded separately in `../checks/FullMatrix/README.md`. The modules are not yet reorganized into a Lake library or an official target submission, and the original `NOT YET` goal is unchanged.

## Normal-form / BK / K28 modules (reviewed components)

The following six files were copied without changes from the independently checked
artifacts of `smx3h3iol`, then rebuilt from this directory with Lean 4.33.1. The
`.olean` outputs are generated in `.scratch/descent-export`, not committed. The build logs
are `../checks/<module>.log`, with resource readings in the corresponding `.time` files.

| file | compiled content | limits that are still explicit |
|---|---|---|
| `K28Cubic.lean` | the concrete `AdjoinRoot hQ`, rational irreducibility, cubic degree, a genuine finite ideal class group, the raw/monic model translation, exact discriminant-polynomial identities and three distinct real roots | at this stage total reality and the curve-field identification were still open (both addressed below); `Dfield = disc(𝓞 K)` and `g ≤ 20` still not supplied by this base module |
| `BKUnits.lean` | for a cubic field, total reality versus unit rank, `kswU = Units.rank`, and the `±1` unit torsion result under total reality | takes total reality as a hypothesis here; K28 total reality and the square-class dimension are supplied in the newer modules below |
| `BKLocalConstants.lean` | the actual curve coefficients, discriminant, exact bad-prime valuations, normalization invariance, and `u=2`, `n=6`, hence `u+n=8`, with named BK input structures | `P1.Prime`/`P2.Prime` in the generic divisor exclusion lemma, the local reduction/minimal-model and prime-splitting facts, and the full BK inequality |
| `BKLink.lean` | equality of the pinned and local-constant curve models; conditional `closedSelmer ≤ 28`, rank upper bound and equality from a stated BK-plus-class input | `selDim` is the closed normal-form approximation, not an already identified canonical `Sel₂(E/ℚ)`; the hypotheses remain undischarged |
| `SelmerUnitClass.lean` | the actual Stoll Selexact/unit/class sequence gives the cardinality and F2-dimensional bound `unit-rank + #S + 1 + classTorsionRank2 (S.integer F)` | this is the weaker S-unit bound, not `g+u+n=g+8`; localized `S.integer F` is not silently replaced by the ordinary integer ring |
| `ClosedSelmerAssembly.lean` | a name for the actual normalized closed Selmer type and lower/conditional assembly lemmas | upper dimension 28, exact correspondence with BK's Selmer group, and the class-rank upper bound are not supplied |

`../checks/K28ModuleAudit.lean` imports the six rebuilt modules and prints the axioms of
the principal K28 and exact-sequence exports. Its replay and all printed main theorem
axiom lists contain only `propext`, `Classical.choice` and `Quot.sound` (some arithmetic
certificates need fewer). No theorem in this section discharges the original rank goal.

Reproduce these checks with:

```sh
export LEAN_PATH=.scratch/descent-export:research/elkies28-rank/checks:$LEAN_PATH
lean -o .scratch/descent-export/K28Cubic.olean research/elkies28-rank/formal/K28Cubic.lean
lean -o .scratch/descent-export/BKUnits.olean research/elkies28-rank/formal/BKUnits.lean
lean -o .scratch/descent-export/BKLocalConstants.olean research/elkies28-rank/formal/BKLocalConstants.lean
lean -o .scratch/descent-export/BKLink.olean research/elkies28-rank/formal/BKLink.lean
lean -o .scratch/descent-export/SelmerUnitClass.olean research/elkies28-rank/formal/SelmerUnitClass.lean
lean -o .scratch/descent-export/ClosedSelmerAssembly.olean research/elkies28-rank/formal/ClosedSelmerAssembly.lean
lean research/elkies28-rank/checks/K28ModuleAudit.lean
```

The `NormalDescent.olean` prerequisite is itself built with `-o` into the same export
folder; its source imports the already checked `DescentToSelmer`/`LowerBoundLocal`
objects. Full lower-bound recompilation is not needed for this replay. Peaks recorded
in these single-module rebuilds were between 6.81 and 6.87 GiB RSS, so avoid concurrent
Lean imports on this VM.

## smx3iooob: field identification, unit squares, BK algebra and matrix hookup

The following further components were checked by the coordinator and are built in the
same export directory. The run's accepted reports are explicitly scoped components.
The recovered field-model artifact had ended without a submission but was subsequently
read and compiled independently; it is not treated as an accepted unexamined report.

* `TotalRealK28.lean` proves `NumberField.IsTotallyReal K28Cubic.K`. Three distinct real
  roots produce three distinct complex embeddings via `AdjoinRoot.lift`.
  `Embeddings.card = Module.finrank ℚ K = 3` proves these exhaust all complex embeddings,
  and conjugation invariance then proves total reality. This is stronger than recording
  three real roots. Build: 2.17 seconds, 6,800,664 KiB.
* `K28NormalBridge.lean` proves that the characteristic-not-two normalization has
  `a₂=-3/4`, `a₄=raw a₄+1/2`, `a₆=raw a₆+1/4`, and that Mathlib's genuine two-torsion
  polynomial is `4*CubicX`. It establishes the two polynomial substitution identities,
  both root-transfer directions, irreducibility, and
  `cubicX_algEquiv_K : AdjoinRoot cubicX ≃ₐ[ℚ] K28Cubic.K`.
  The map and its surjectivity are verified on the generating roots by
  `x=(1-3β)/4` and `β=(1-4x)/3`; no change of presentation quietly identifies unrelated
  polynomials. Build: 2.70 seconds, 6,883,448 KiB.
* `FieldTransport.lean`, used by `K28NormalClassAdapter.lean`, moves the ordinary ideal
  class group's 2-torsion dimension across a genuine ring equivalence. Therefore the
  concrete relation-matrix conclusion `classTorsionRank2 ≤ 20` can be stated either at
  `K28Cubic.K` or at the cubic field generated by the normalized curve's 2-division
  x-coordinate. `hgen`, `hA`, and `hk` remain exactly the external generation, relation,
  and matrix-rank inputs. The class adapter builds in 1.97 seconds.
* `K28SelmerAdapter.lean` and `UpperGapUnified.lean` remove the real duplicate-`elkies28`
  import clash, then assemble the already compiled normal-form DESCENT theorem with the
  ordinary ideal class group, the concrete K28 field and the actual `NormalSel` type.
  `rank_eq_twentyeight_of_payload` remains conditional on `hgen`, `hA`, `hk`, and
  `bk : dim NormalSel ≤ g+8`. The full m1 reproduction, including its expected duplicate
  import failure and 17 axiom checks, completed in 10.37 seconds.
* `BKClosedSelmer.lean` proves the S-unit-square injection and the exact cardinality
  product for the generic field-theoretic closed S-integral group. Its lower bound and
  negative controls demonstrate that this generic object comes with a `Units.rank+|S|`
  unit contribution and a LOCALIZED S-integer class-group contribution. That does not
  yield BK's `g+u+n`, and the generic object is not silently identified with the
  elliptic `NormalSel`. The complete cohomological local-BK analysis is still missing.
* `UnitsSquareClasses.lean` uses `ModN.natCard_modN`, `NumberField.Units.finrank_eq` and
  the proved total reality/unit-torsion classification. For a totally real cubic K it
  proves the integral-unit-square quotient has cardinality `2^(rank K+1)` and F2 dimension
  `rank K+1`; at K28 these are 8 and 3. No explicit fundamental units are selected.
  Build: 2.70 seconds, 6,831,804 KiB.
* `NormalFieldModels.lean` retains the independently checked older GP polynomial as an
  intermediate model: `q(4X)=64 f_normal` and `q(1-3T)=-27 hQ(T)` pointwise. This is
  compatible with the direct `cubicX` bridge above; the older GP script supplied only
  the candidate, not the Lean proof.

All these certificates use only `propext`, `Classical.choice` and `Quot.sound` in their
axiom reports. In particular the complete `cubicX_algEquiv_K`, total-reality instance and
unit square-class result are not premises of the final theorem; they are proved Lean
results now. What is still missing is a proof of the BK bound for the actual elliptic
`NormalSel`, the factor-base generation theorem (quadratic Dedekind GRH), and importing
the external ideal-relation and matrix-rank certificates in an axiom-free way. The exact
unconditional `rank_elkies28` goal remains open.

## Norm-square and norm-restricted descent components

`KummerNorm.lean`, `NormRestricted.lean`, and `NormE28.lean` are independently rebuilt
components from the latest loop. They replace a merely hypothesized refinement by actual
characteristic-polynomial/matrix and subgroup arguments. The persistent files, rather
than scratch versions, were rebuilt at the end of the loop.

### Exact norm identity and the kernel

`norm_Cx_sub_X_eval_f` proves that
$$\operatorname{Norm}_{\mathrm{RootField}/K}(C_x-X)=f(x),$$
using the power basis, `charpoly_leftMulMatrix`, `Matrix.eval_charpoly`, and the correct
`Algebra.toMatrix_lsmul` scalar matrix theorem. It does not introduce a splitting field.
`norm_Cx_sub_X_square` then uses the curve equation to show that this root-class norm is a
square in the base field.

`NormSquaredSelmer` is the kernel of that induced norm on square classes.
`μX_mem_normSquaredSelmer` verifies that Stoll's actual nonrational-root Kummer
representative obeys it. These are the restrictions appropriate to this curve, for which
lack of rational two-torsion is separately certified. No separate ambiguous handling of
a two-torsion representative is silently used instead.

### Finite restriction

`NormRestrictedSelmer S` intersects that kernel with Stoll's actual closed `selmerGroupA`.
Its range and finite-properties are proved under the same local and finite-generation
hypotheses as the previous descent result. `rank_le_normRestrictedDim` still has the
original Stoll Kummer map and kernel exactly `2Point`; no new rank loss is introduced by
the extra norm condition. This is a new finite F2 target with actual descent, not a
repackaging of `bk : NormalSel ≤ g+8`.

`NormE28.lean` specializes all of it at the real bad-prime set of the normalized Elkies
model. The proved outputs are:
* `rank_elkies28_le_normRestricted : finrank ℤ elkies28.Point ≤ dimNormSel`;
* `dimNormSel_ge_28 : 28 ≤ dimNormSel`, from the independently proved 28-point lower bound;
* `rank_elkies28_eq_28_of_dim_le_28`, conditional only on the numerical input
  `dimNormSel ≤ 28`.

The remaining numerical task is more meaningful than the old too-large `NormalSel` cap:
study the explicit norm-kernel and local Kummer-image conditions on this actual finite
subgroup. It does not itself compute its dimension or prove `28` unconditionally. It is not
called the canonical `Sel₂(E/ℚ)` merely because it now includes the necessary norm-squares.

### Current verification

Each file was rebuilt with only `propext`, `Classical.choice`, and `Quot.sound`.
`KummerNorm` took 2.61s and max RSS 6,821,948 KiB, `NormRestricted` 3.13s and 6,821,476 KiB,
and `NormE28` 2.46s and 6,813,176 KiB. The source/import directory option is the same export
folder containing the previously checked descent foundation. A new bounded research run
addresses norm-kernel dimensions, local images, exact finite bad-prime/rank certificates,
and independent counterexamples. The final original `rank_elkies28` gate is unchanged.

## Literal normalized bad-prime set

`BadPrimesE28.lean` proves the exact set level `badPrimes_eq`: the original-descent
`e28Normal.badPrimes (𝓞 ℚ)` equals the union of `{v | v.valuation ℚ 2 ≠ 1}` and
`{v | v.valuation ℚ (ElkiesBK.ΔZ : ℚ) ≠ 1}`. This is a Lean calculation of the literal
set used by the previous descent modules, with the correct coefficient normalization and
nonunit inequalities, not an ad hoc twelve-element replacement. The three coefficient
supports are discharged by clearing denominators and using `v(2)=1 ⇒ v(4)=1`; numerator
primes of the three large polynomial integers play no support role.

The module matters for the norm-restricted descent and for the proposed size calculations:
their place counts must start from this equality, not from alternative bad-prime lists.
Formal instantiation back to its exact place types was independently rebuilt in 3.64s.
It does not show the cardinality is 12, prove `Nat.Prime P1/P2`, or show the needed
`natGenerator`/span membership conversion. Those are distinctly open, and no Selmer
dimension or rank conclusion is claimed from it. The newer root count `26` remains PARI
evidence, not a `decide` certificate.

## Odd-degree norm and local-condition matrix modules

`NormSquareSplitting.lean` proves, for every finite odd-degree extension `K/Q`,
that a rational is square in `K` iff it is square in `Q`, that the norm of a
rational scalar is that scalar times a square, and that scaling a nonzero-norm
class by a rational changes its norm square class exactly by the rational square
class.  All seven declarations were rebuilt and their K28 instantiations
compiled.  The source is byte-identical to the independently checked m1
artifact.  This does **not** prove the full S-unit norm formula or any
`NormRestrictedSelmer` dimension.

`LocalRankMatrix.lean` proves the common-kernel/evaluation rank-nullity theorem,
a section-based full-rank theorem for nonempty block sums, and the finite
12-by-26 example with rank 12 and kernel dimension 14.  Its 16 axiom reports are
standard; an independent GF(2) computation agrees.  The block example is not a
proof that actual norm valuations form this matrix.

Under the separately stated standard S-unit and splitting assumptions, these
components give the conditional accounting dim(norm-kernel on S-units) =
26+2+1-(12+1) = 16 and a closed-model bound `16+g_S`.  That bound needs a sharp
localized class rank, not merely the previous `g_S≤g≤20`.  The actual bound's
H1/H2/H3 obligations and all remaining assumptions are reviewed in
`../checks/NormSquareReview.md`.  Neither the candidate `16+g` nor `28` is an
established Selmer dimension.  The original exact target remains open.

## Strict norm boundary and the localized computation

The recovered (unreported by its member) `NormBoundary.lean` has now been
independently rebuilt.  For the actual normalized Elkies model the constant
square class `-1` belongs to the closed `selmerGroupA` but not to the norm-square
kernel, so `normRestricted_lt_selmerGroupA` is an actual strict inclusion.  Its
exact gain law is
`|selmerGroupA| = |NormRestrictedSelmer| * |normImage|`, and the displayed
bounded Kummer map retains exact doubling kernel.  This is a real strictness and
finite-group component, not a numerical Selmer bound.  All 22 principal and
imported-chain axiom checks are standard; see `../checks/NormBoundary.log` and
`../checks/NormSquareReview.md`.  No claim is made that this was a submitted
swarm result.

`../checks/LocalizedClass/README.md` independently computes what the old KSW
relation matrix says about the new localized-class problem.  Deleting its 17
available bad-prime columns gives rank 92,606 and nullity 15, confirmed both by
a 17-by-20 dual rank-5 computation and by direct M4RI elimination with all 15
right kernels rechecked.  With the existing GRH generation and exact ideal
inputs this gives `g_S0≤15` for the 20 primes above the nine small bad primes.
The three large ramified prime classes are not located by that payload; they
would have to cut three independent dimensions for the candidate norm formula
to reach 28.  A bounded repeated-root probe found no suitable small-factor-base
relation.  These are finite matrix results and a precisely exposed remaining
class certificate, not the missing actual upper bound or an axiom-free solution.

## Row-space elimination transcripts and actual 128-step instance

`RankCert2.lean` generalises leading-column rank certificates from original rows
to arbitrary row-space witnesses and proves strict/necessity toy controls.
`Transcript.lean` implements the bitwise XOR transcript design, preserving row
space by strong induction and proving the leading conditions from `Nat` bit
operations.  The generated 4.86 MB `PayloadTranscript.lean` then uses ordinary
`decide` to prove the scoped bound `128≤rank` for the real KSW matrix's first
128 source rows.  It does not certify 92,618 steps.  The independent build took
50.16 s (9.55 GB max RSS), and 18 main/generated axiom reports are standard.

The larger 1024/4096-step instances are independently regenerated and
script-checked, not kernel-certified.  A revised duplicate-lead negative
control appends a complete valid old witness instead of first breaking its XOR
equation.  All commands, source/CSR comparisons, timings and this correction
are in `../checks/RankTranscript/README.md`.  The original universal claim that
no witness-carrying kernel proof could exist was rejected and withdrawn; only
the measured impracticality of this specific greedy strategy is retained.
These components do not affect the main `NOT YET` rank result.

## Large-prime derivative relation: scoped no-go

`DerivativeRelationNoGo.lean` proves only the abstract F2 fact that three
vectors satisfying `x+y+z=0` cannot be linearly independent.  The arithmetic
input is separately and exactly rechecked in
`../checks/DerivativeRelation/README.md`: the real maximal K28 model satisfies
`(h'(theta))=J_small*r1*r2*r3`, with all factors of `J_small` localized away
by `S0`.  Consequently the three actual large ramified classes sum to zero in
`Cl(O_K,S0)/2` and cannot be independent as planned.  This GRH-free no-go gives
no new numerical Selmer/class bound and does not exclude rank-3 *lifts* in a
presentation whose relation kernel is still unknown.  The external HNF ideal
identity is not claimed to have been formalized by this small Lean file.

## Localized interface, local residual rank, and model counterexample

`LocalizedClassInterface.lean` transports ordinary factor-base generation and
integral relations through `ClassGroup.extendedHom`.  hkill replaces a false
requirement that retained generators generate the ordinary class group.
Interfaces for conditional 15 and three-extra-local-relation 12 bounds retain
their numerical/hgen/hA/hB hypotheses; actual K28 labels and extra relation
data are still missing.  The f=2 and r2u parity reductions are included.
All ten main and two consumer checks use only standard axioms.

`LocalNormRank.lean` proves that dimU=28, dimV≤31 and rankφ≥3 force equality
with a common kernel provided U is contained there.  Its companion
`../checks/LocalNormResidual/README.md` computes exact norm kernels at
3,5,7,11,13 and infinity: 27 ambient, norm rank 11, kernel 16, Kummer 8,
residual 8, with strict norm-not-Kummer witnesses and a sufficient selection
of eight old rows.  An independent exhaustive verifier passes, but no global
V, global local-coordinate presentation or rank-3 witness has been obtained.
The 2-adic place and actual factor/S-unit bridge remain outside this scope.

`../checks/BKCountermodel/README.md` gives the ordinary factor-level countermodel
E:y²=x³-x-1.  Certified class number one, explicit minimal/reduction/splitting
data, and scalar cubing imply its closed norm-kernel dimension is 2, while the
genuine BK/canonical-Sel₂ bound is 1.  This rules out applying BK universally
to the generic norm-closed model.  It is not an Elkies counterexample and does
not forbid an independently established g_S≤12.  These distinctions are
explicitly recorded in ledger #141–#156.

## Recovered factor/unit bridge and sparse literal rank certificate

The m1 norm bridge required an audit rather than blind recovery: the donor
`FactorUnitDimension.lean` had `sorryAx` in its localized proof.  A single
explicit `change` converting the generic unit-class cardinal inequality to the
actual factor subgroup repairs that defect without new premises.  All seven
modules now compile with standard axioms.  In particular the final localized
version is clean, and the coordinator-added `NormUnitLocalized.lean` gives
`dimNormSel ≤ 16 + classTorsionRank2(T.integer ...)` **under explicit numerical
hypotheses** `dimE28UnitSquare=29` and at least 13 norm images.  These two facts,
factor aliases and class-data transport are still absent.  See
`../checks/FactorNorm/README.md`.

`SparseRowCert.lean`, `PayloadDataOnly.lean`, `PayloadSortedOnly.lean`,
`PayloadMinLinear.lean`, `PayloadOtherLinear.lean`, and `PayloadSparseFinal.lean`
actualize a kernel-checked rank lower bound of **15,520** on the full set of
sparse leading CSR rows.  Independent regeneration matches every literal CSR
row, and the six production modules and the concrete-matrix consumer pass
standard axiom checks.  This does not certify full rank 92618 or any class
generation upper bound.  File bindings, sequential build receipts and memory
limits are in `../checks/SparseRowCert/README.md`; the data-definition olean is
large and a few `decide` phases require close to 15 GB, so runs must be serial.

The `smx441els` run's `solved` marker labels four accepted bounded directions;
it does not mean the main rank theorem was proved.  Recovered but unreported
artifacts are only included after separate reading, compilation and scope
review, including the rejected donor `sorryAx` case above.  Current ledger
entries are #157–#164 and the main gate remains open.

## Localized-data closing adapter

`NormUnitClosingAdapter.lean` is a checked exact conditional adapter: under
hU:29, him≥13 and hg≤12 on the explicitly localized FactorPrimesAbove integer
class ring, it proves `dimNormSel=28` and the pinned
`Module.finrank ℤ elkies28.Point=28`.  Another hypothesis and the 28-dimensional
lower bound force hg to be sharp with rank exactly 12.  All seven declarations
and the explicit T.integer consumer are axiom-clean and independently rebuilt.
None of hU, him or hg is discharged, so this is not a replacement
`OMA.solution`; see `../checks/NormUnitClosing/README.md` and ledger #165–#167.

## Scalar norm-image injection (13-dimensional base)

`ScalarNormImage.lean` builds the actual scalar S-unit map to the literal
FactorPrimesAbove units and square classes via `valuation_algebraMap_eq`.
The cubic norm identity establishes
`unitNormClass ∘ scalarSquareClassMap = baseUnitSquareToModPow`, whose base map
is already injective.  Therefore base unit square classes inject into the
actual norm range.  With explicit `badPrimes.ncard=12`, the S-unit rank formula
and exact ±1 torsion produce 13 independent norm images.
`ScalarNormConsumer.lean` plugs this into the repaired localized norm bound,
retaining hU=29, hcard=12 and hg≤12 and producing only a conditional rank 28.
The scalar component is now real, but none of those numerical inputs is proved
thereby.  All 11 declarations have standard axioms; see
`../checks/ScalarNorm/README.md` and ledger #168–#170.

## Base primality/cardinality, unit fibres, and the final two inputs

`PrattCertificates.lean` proves P1/P2 prime by recursively verified Lucas
certificates (19 nodes total), with factor-products via `norm_num`, primitive
root/power checks via `reduce_mod_char`, and Mathlib's `lucas_primality`.
It discharges the former external primality obligations in `prime_dvd_ΔZ`.
`BadPrimePlaces.lean` then proves `Set.ncard (e28Normal.badPrimes (𝓞ℚ))=12`
using `Rat.HeightOneSpectrum.primesEquiv`, `natGenerator` and the explicit
divisor list of `2*ΔZ`.  `HimClosed.lean` makes him an actual theorem without
an ncard assumption.  It proves only the base-set part of #121; local splittings
and all arithmetic requirements of #184 remain.

`UnitSquareRank.lean`, `UnitRankTransport.lean`, `PrimeAboveFibres.lean`,
`UnitSpaceBridge.lean`, and their built factor-ring dependency prove exact S-unit
square-class dimensions and invariant unit rank under ring isomorphism.  At
the actual factor the unit rank is two, so hU=29 iff T.ncard=26.  All 30
reports have standard axioms.  The count 26 remains to be computed from their
proved disjoint prime-fibre or ideal `primesOver` presentations, not from the
suggestive form of the size formula.

`NormUnitFullAdapter.lean` consequently reduces the original theorem to only
`T.ncard=26` and class rank≤12 on `T.integer (AdjoinRoot e28Factor)`; no extra
hcard/him or ordinary class substitution is present.  This last conditional
interface builds in 2.43s with standard axioms.  Recovered m3/m5 source generators
and all clean rebuild logs are under `../checks/BadPrimePlaces/`,
`../checks/UnitSpace/`, and `../checks/NormUnitFull/README.md`.

## Rank-one kill and direct fibre consumers

`RemainingTwoInputs.lean` adds literal under-fibre and ideal-primesOver sum
versions of the closing arrow.  Fourteen selected source modules and their 87
principal axiom declarations were rebuilt and found standard; the
independent final consumer demonstrates only two literal hypotheses (the sum
26 and actual localized class rank≤12), with no hidden ordinary-class form.

`LocalNormRankOne.lean` proves the actual `kummerImage` has dimension exactly
`finrank_Z E_normal.Point`, via ker(normMu)=doubling and trivial 2-torsion.
Consequently, if dimNormSel≤29, any genuine nonzero F2-linear functional which
kills normMu on all points forces original finrank≤28.  It uses the exact
Kummer/range cardinal computation and normalization equivalence.  The literal
26/hg≤13 specialization is included.  All nine axiom reports are clean.

Neither the nonzero global φ nor its kill witness is supplied: local residual
JSON is not such a global linear map.  If another input produces dimNormSel≤29,
only one true extra condition is required; downgrading that to the old point
rank would be invalid.  See `../checks/LocalNormRankOne/` and the open rank-one
ledger #191, separate from the direct hg≤12 route.

## The conditional localized obstruction, saturated free lattice and p=3 fibre

`LocalizedClassNoGo.lean` proves the literal 17x20 dual rank 5 with a minor and
repetition factorization, its 15-dimensional quotient, and ≥13 after a further
sum-zero triple quotient.  It gives a conditional obstruction to gS≤12 when old
ordinary exactness and small-localization are exact; ordinary generation, a
separate elliptic class lower bound, and literal localized naturality are not
silently supplied.  See its full scope in `../checks/LocalizedClassNoGo/`.

`RamifiedLocalNormScope.lean` shows every nonzero triple with x+y+z=0 spans 2,
with no need for pairwise independence as roots.  The additional local norm
no-go shows N(alpha)=±p does not obstruct principality at completions, but says
nothing about the actual three ramified images being nonzero mod2.  The names
Dfield and the split3 data are expressly not treated as Lean field-discriminant
certificates.  Its detailed input scope is in
`../checks/RamifiedLocalNormScope/`.

`Cert28Saturation.lean` proves that one literal pinned-curve 28-point family is
integrally independent and mod-2 saturated (no outside R has R+R in its lattice).
This uses the certified local characters and precise doubling/variable change
calculations, not numerical heights.  It is not an assertion that this saturated
lattice covers E(Q), nor continuation of saturation across odd primes.  The
rebuilt proof and all main axiom checks are listed in
`../checks/Cert28Saturation/`.

`K28PrimeThree.lean` proves actual K28 has exactly three primes over 3, through
its computed derivative norm and a normalized-factor distinctness/exhaustion
certificate.  It additionally shows Kummer-Dedekind over 3 coprime to the
index/conductor exponent.  `PrimeThreeLiteral.lean` takes this into the actual
normalized-factor under-fibre (giving cardinal 3 for the v3bad summand).  It
uses ordinary ideal maps and explicit rational-integer comparison of the
under/liesOver structure, so the point count is not simply transplanted by
forgetting the base.  All twelve outputs in these two files are standard.
The fibre sum still needs p=2 and the other ten.  See
`../checks/PrimeThree/README.md`.

At ledger #206, GP's splitting output is still only a target: prove the p=2
fibre, then the other ten, or compute dimNormSel≤29 and obtain a nonzero
Kummer-killing functional.  These limitations supersede any reading of the
bounded run name `solved` as proof of the original equality.

## Exhaustive fibre sum with the proved p=3 endpoint

`BadPrimeFibreSum.lean` proves the literal normalized bad set's under-fibre sum
expands into twelve actual terms, using an equivalence with the twelve named
rational-prime subtype.  `badPlace_three_eq_v3bad` proves that list entry 3 is
the previous bad place, so the already certified count 3 can be inserted.
Each remaining fibre is genuinely converted by
`fibreCard_badPlace_eq_K28_span` into K28 `primesOver (span p)` using actual
ideal transport and base-int/rational compatibility.

Then the eleven other numerical K28 counts equal 2 yield precisely
`2+3+3+9*2=26`, and hence `FactorPrimesAbove.ncard=26`.  So the next thing to
provide is exactly these actual ordinary certificate files, not more generic
fibre bookkeeping.  They remain hypotheses along with `classTorsionRank2
(T.integer (AdjoinRoot e28Factor))≤12`, GRH generation and the final OMA goal.
The compilation takes 3.68s, prints standard axioms on nine selected
 declarations, and is retained in `../checks/PrimeFibreSum/README.md`.


## Completed prime fibres and actual 26-place count

The actual ordinary K28 fibres are now certified at all twelve bad primes.
`K28PrimeFive`, `K28PrimeSeven`, `K28EtaGenerator` and
`K28PrimeElevenThirteen` supply 5, 7, 11 and 13; `ExponentDiscriminant` and
`K28RepeatedRoots` supply the four big square-free-power-basis cases.
`ConductorDiscr`, `IntermediateDelta`, `IntermediateSquare`,
`IntermediatePolynomial` and `IntermediateFibres` supply 17 and 19 through a
second explicitly integral generator and repeated-factor exhaustion.
`K28PrimeTwo` handles the unavoidable dyadic index problem by ideal
membership, two distinct residue ideals and the v_2(Norm(delta))=2 exclusion of
three primes. No GP maximal-order splitting assertion enters.

`BadPrimeFibreProgress.ncard_primesAbove_eq_26` then instantiates the common
literal transport with these actual certificates. Consequently hU=29, him>=13
and dimNormSel<=16+g_S are unconditional. The Kummer lower bound also forces
`g_S>=12` on the actual localized ring. The final OMA goal is still NOT YET:
only g_S<=12 remains for the direct route, and g_S<=13 plus a genuine Kummer
kill is needed for rank one. `GlobalNormWitness` gives generic nonzero-proof
machinery for such a functional, not its specialization or Kummer kill.
Receipts are `../checks/PrimeFibreProgress/`.
