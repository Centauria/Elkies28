# Elkies28: a conditional rank theorem and its exact formalization boundary

**Status: LOCAL CONDITIONAL MATHEMATICAL DRAFT — NOT A SOLUTION OF THE
ORIGINAL LEAN TARGET.** The original proposition has no GRH/ERH hypothesis,
so no `OMA.solution` for the exact **equality** has been produced. The
identically named declaration in `LowerBoundLocal.lean` proves the separate
lower bound `28 ≤ finrank`, not the target equality. No `OMA.disproof` is
claimed either. This report is not a `solved-elsewhere` notice, a proof PR,
or a claim that general ERH is solved.

**Publication status (2026-12-01): hold locally.** The user has subsequently
decided not to notify LeftToSolve or publish this conditional package for now.
No associated new desk note, public branch, or proof/reduction PR has been
created. External publication requires a renewed explicit instruction. The
local report is still being reviewed for correctness and evidence scope.

## 1. Exact result under the stated hypothesis

Let `E28` be the literal curve in the pinned formal-conjectures statement
(commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, line 425). Its target is

```lean
Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28
```

Assume the mathematical correctness of Axiom Math's report
*The Extended Riemann Hypothesis for Dedekind zeta functions of totally real
fields*, hexagon:2611.01389v1, including its exact applications of its three
external literature inputs. Then the computations and deductions documented
below give

```text
rank E28(Q) = 28.
```

This is not an assertion that the Axiom preprint has been reproved here. The
preprint repository is
https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301,
commit `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`; the current public main
pointed to this same commit when checked on 2026-12-01. The report is only
partially reviewed in-house according to its publication page. Its substantial
new argument was not independently rebuilt or completely reviewed in this
project.

The route here is algebraic 2-descent/class-field generation. It does **not**
add GRH for the Hasse--Weil L-function of `E28`, and it does **not** use BSD.

## 2. External inputs, kept separate

### 2.1 Analytic report being used conditionally

For a totally real field `F`, Axiom's trivial-character public Lean endpoint
has the shape

```lean
entireRayHeckeL F (normRayClassChar F (1 : DirichletCharacter ℂ 1)) ρ ≠ 0
```

when `Re(ρ) > 1/2`. The source definition is a pole-removed entire Hecke
continuation, without the gamma factors; it agrees with the corresponding
ideal series on `Re(s)>1`.

`K28` is totally real. Under Milne's all-place convention, an unramified
quadratic extension `L/K28` remains totally real because every real place of
`K28` remains real in `L`; this is not the assertion that every quadratic
extension is totally real, nor does it confuse narrow and ordinary class
fields. The corresponding factorization `ζ_L = ζ_K L(s,κ)` gives the RH input
for the quadratic class characters used by BDF.

### 2.2 Three named literature inputs

The report's `external.lean` declares precisely these extra axioms:

| declaration | primary source used in the checked specialization |
|---|---|
| `External.averagedColmez` | Yuan--Zhang, Annals 187 (2018), Theorem 1.1, with the 2023 erratum: https://doi.org/10.4007/annals.2018.187.2.4 |
| `External.dasguptaKakde` | Dasgupta--Kakde, Annals 197 (2023), Theorem 1.3/(6): https://doi.org/10.4007/annals.2023.197.1.5 |
| `External.dkswDyadicUnits` | Dasgupta--Kakde--Silliman--Wang, *The Brumer--Stark Conjecture over Z*, arXiv:2310.16399v1, Theorem 1.1/(3), a **preprint**: https://arxiv.org/abs/2310.16399 |

They are legitimate mathematical literature inputs stated as explicit axioms
in the report repository, not proofs in this project's standard-axiom Lean
scope. This distinction is substantive: formalizing/discharging them is a
real remaining task, not a cosmetic import.

### 2.3 What the source-application audits actually checked

* **Colmez.** The formula has the finite uncompleted quadratic L-function,
  the `2^[k:Q]` CM-type average, and `|disc F|/|disc k|` with the stated
  metric convention. The final endpoint really consumes `hAvg`; the
  apparently second marked-height input is not a hidden extra axiom. The
  stage-height/discriminant algebra and the geometric constancy/determinant
  hypotheses are visible in `ConjugateDatum.lean:1858--1958` and downstream
  assembly code. This was source/specialization checking, not a reproof of
  Yuan--Zhang or all the surrounding geometry.
* **Brumer--Stark.** The checked DKSW specialization retains the sets S,T,
  the large-residue smoothing condition, complete splitting via the trivial
  stabilizer, inverse-prime valuational character identity, every finite and
  complex absolute-value condition, and the congruence at T. The principal
  `(s−1)` normalization changes a sign at `s=0`, but the relevant dyadic
  depletion factor is zero and the matching theta sum is proved zero; the
  sign therefore causes no error. The odd DK path retains the full
  contragredient Q/Z ray-class dual, the `Z[1/2][G]/(1+c)` minus ring, the
  sharp Stickelberger word, and the Fitting transport. This was comparison
  to the retained primary PDF statements and actual Lean declarations, not
  a proof of these long theorems.

Reports and retained primary source hashes are in
[the four-interface directory](checks/TotallyRealERHInterfaces/README.md),
especially [averaged Colmez](checks/TotallyRealERHInterfaces/averaged-colmez-application.md)
and [Brumer--Stark](checks/TotallyRealERHInterfaces/brumer-stark-application-certificate.md).

## 3. Continuous mathematical chain below the analytic hypothesis

Write `C = Cl(K28)`. Let `S0` consist of the 20 primes above the nine small
bad primes `2,3,5,7,11,13,17,19,48463`, and `S` of the 26 primes over all 12
bad primes. Denote the corresponding class-group mod-2 dimensions by `g`,
`gS0`, and `gS`. These objects are distinct; `15` is not the ordinary global
class-group rank.

### Step A: analytic input to mod-2 small-prime generation

For a quadratic obstruction character of `C/C^2`, the BDF Weil explicit-formula
proof requires only the quadratic unramified Hecke-character RH and the
Dedekind zeta term, not all mixed-sign Hecke characters. All-place unramified
quadratic extensions above the totally real `K28` stay totally real. The
assumed Axiom half-plane nonvanishing plus standard functional-equation
reflection therefore supplies the needed quadratic Dedekind GRH input.

The precise completed-zeta convention uses finite nonzero gamma/discriminant
factors inside the open critical strip. At `s=1`, the pole-removed value is
the residue, not `ζ(1)`. The seven public Axiom Lean declarations do not
package the reflection; see the formal boundary in §5.

### Step B: exact BDF numeric certificate at T=200440

BDF, *Small generators of the ideal class group*, Theorem 2.1 and Corollary 2.2
(author text https://www.math.u-bordeaux.fr/~kbelabas/research/OnBach.pdf),
have a genuine finite sum, including prime-ideal powers. The scalar
`2(log|D|)^2` is **not** the theorem used to certify generation. At
`T=200440`, the independent 200-bit interval replay uses 18,300 summands and
gives

```text
S(200440) - D(K28)
 > 0.1043537788500273131331202241630929966.
```

This is a strictly positive interval lower endpoint. The old 200439 and new
200440 threshold parameterizations refer to the same set of integral prime
norms (both thresholds are non-prime-powers). This audit does not claim the
threshold is minimal.

Receipts: [merged BDF/factor-base report](checks/TotallyRealBDF/README.md),
original source report and 200-bit output in that directory. Only the prime
sieve was changed from repeated SymPy primality queries to an upfront integer
sieve; the mathematical sums/constants/isolated-exception rules were not
changed.

### Step C: retained factor base and ordinary class bound

KSW's `VerifyRank28.mag` builds its original factor base by retaining precisely
`Degree(q[1]) eq 1` ideals during the decomposition of the rational primes
below its Bach bound. Its original factor base has 92,945 degree-one prime
columns, which are preserved as hash-identified saved labels in this project's
full-matrix payload. The matrix verification is independent of deriving that
count from a fragment of Lean fibre theorems. Its 307 **mod-2 empty** deleted
columns have least underlying prime 504817, all above the BDF threshold,
leaving 92,638 columns. This is not a claim that those columns are empty as
integer vectors; integer emptiness is not needed.

A fresh cross-check enumerated 33,053 prime ideals over rational primes at
most 200440, with 18,106 satisfying `Np < 200440`. Three are cubic inertial
and hence principal. For a degree-two prime `J` in a cubic field, its partner
`I` is degree one, unramified with `IJ=(p)`; consequently `[J]=[I]^{-1}` and
`Np` implies the same threshold for the partner. The other 18,103 small prime
ideals therefore reduce to retained degree-one classes. The exceptional
prime-index places and ramified patterns are independently represented in
`checks/ClassGenerationSurvey/VerifyFibres.log`.

**Thus the other report's missing final-factor-base completeness assertion is
supplied by actual deleted-column data, not by the presence of an `assert` in
the original Magma script.** Nullity alone is not being used as generation.

Under the quadratic Dedekind GRH hypothesis, the retained primes generate
`C/2C`. All 149,155 principal-ideal rows are verified relations, so they lie
in the kernel of the class quotient; relation completeness is not required.
The recorded full-matrix elimination gives rank 92,618 in 92,638 columns,
hence

```text
g ≤ 92638 − 92618 = 20.
```

The existing independent HNF and M4RI jobs, the three matrix hashes, and the
20 right-kernel vectors are recorded in
[FullMatrix/README.md](checks/FullMatrix/README.md). A fresh replay compared
all integer rows and every kernel vector against every original row; the
expensive HNF elimination and M4RI rank jobs themselves were not repeated
merely for this report. [Matrix replay](checks/TotallyRealBDF/LocalMatrixReplay.log).

### Step D: small localization gives gS0≤15, not ordinary g=15

The exact list of 17 degree-one small-bad columns is checked literally by
[BuildLocalized.py](checks/LocalizedClass/BuildLocalized.py) against the saved
column labels. These are not merely inferred from the Lean total-fibre
cardinality 26. The actual residue-degree classifications, including the
degree-two partners at 7,11,13, and the total 17/20 counts are additionally
checked by the external `nfinit`/`idealprimedec` replay in
`checks/ClassGenerationSurvey/VerifyFibres.log`; the full-matrix/localization
ranks remain external finite arithmetic, not Lean theorems. Removing these
17 columns leaves a 149,155 by 92,621
integral relation matrix. Direct M4RI elimination recorded rank 92,606 and
nullity 15; a 17-by-20 dual rank check agrees. At 7,11,13, `(p)` makes the
degree-two partner redundant mod 2. With ordinary mod-2 generation,
localization gives a surjection onto the small-localized class group, with
unneeded outside classes killed. The retained verified relations therefore
give

```text
gS0 ≤ 92621 − 92606 = 15.
```

This requires the generation statement and the genuine localizations. Matrix
nullity alone still proves neither. Details:
[LocalizedClass/README.md](checks/LocalizedClass/README.md), and the abstract
consumer [LocalizedClassInterface.lean](formal/LocalizedClassInterface.lean).

### Step E: exact kernel W and gS≤13

The canonical localization `e: C0→CS` is surjective. For each large bad
prime, `(p_i)=r_i²u_i`, with both `r_i,u_i` degree one. Since `u_i` vanishes
in `C0/2C0`, the induced kernel is the span `W` of the three ramified classes.
Surjectivity or dimension of `W` alone would not suffice; one uses the exact
sequence

```text
0 → W → C0/2C0 → CS/2CS → 0.
```

Two explicit Kummer products are proved by the external exact arithmetic to
descend to characters of the **true** small-localized class quotient. After
the corrected `iso = -(theta+k)/c1` identification, their Frobenius parities
on the three large classes are 110 and 101. The derivative ideal relation
makes the three coordinates sum to zero. These certificates yield `dim W=2`
independently of the generation assumption (but are not yet a full Lean
import). Therefore, once `gS0≤15` is supplied,

```text
gS ≤ 15 − 2 = 13.
```

[ClassCharacterDimTwo/Claim.md](checks/ClassCharacterDimTwo/Claim.md) contains
the corrected field identification, even valuations, all small finite and
real splitting checks, and the big-prime symbol computations.

### Step F: descent, 26 places, and the real-sign Kummer functional

The normalized 2-division cubic field is identified with the intended K28
model by separately checked Lean field-model transports; the original
Weierstrass model with `a1=a3=1` is not incorrectly used as Stoll's
characteristic-not-two normal form. The actual normalized bad-prime fibre
certificate proves `FactorPrimesAbove.ncard = 26`. Together with unit/norm
dimensions, this gives

```text
dim NormSel ≤ 16 + gS,
```

for the actual normalized norm-restricted space on the actual localized ring.
For ordered real roots `r1<r2<r3` of the normalized cubic, the curve equation
and the no-rational-two-torsion facts force `(x−r2)(x−r3)>0` for the Kummer
representative used at a point. The paired real-sign character is nonzero,
using `rho=f'(theta)/N(f'(theta))` and the negative discriminant, and it
kills `normMu(P)` for every affine point and infinity.

Hence the Kummer image omits at least one dimension. With `gS≤13`,

```text
rank E28(Q) ≤ dim NormSel − 1 ≤ 16+13−1 = 28.
```

The independent lower bound `rank E28(Q) ≥ 28` gives equality. The existing
unconditional lower-bound/class-kernel statements also force `gS≥13`, so the
remaining unconditioned numerical input is precisely `gS≤13`, not `gS≤12`.

The completed real-sign sources are
[RealKummerKill.lean](formal/RealKummerKill.lean) and
[RealSignClosure.lean](formal/RealSignClosure.lean). The latter has the exact
endpoint `rank_elkies28_eq_28_of_localized_class13`, taking only the genuine
localized class bound as its premise. No new `OMA.solution` for the exact
equality is created by this report.

## 4. What is actually Lean-proved in this VM (Lean 4.33.1)

These declarations have checked axiom reports contained in
`{propext, Classical.choice, Quot.sound}`, not a blanket assertion that every
external arithmetic computation has been kernel certified.

| checked component | scope |
|---|---|
| the lower-bound submodule `LowerBoundLocal.lean` via `OMA.solution` | exactly `28 ≤ finrank ℤ elkies28.Point`, together with locally checked finite generation/point certificate dependencies; this is not the equality |
| prime covering and place-count builds through `PrimeAbove26` | literal normalized bad-prime set, fibre total 26, unit-dimension bounds |
| `RealSignClosure` and its independent consumer | nonzero genuine real-sign functional, kills all-point norm images, `gS≥13`, and exact original rank equality conditional on `gS≤13` |
| `CriticalStripCertificate.lean` | open-critical-strip RH from right-half-plane nonvanishing plus an explicit continuation identity `hPZ` and same-continuation completed functional equation; exact gamma/discriminant factors |
| `LocalizedThirteenInterface.lean` and its consumer | the literal class-group 2-rank bound `≤13` from surjective induced mod-2 map, exact kernel `W`, `dim W=2`, and `classTorsionRank2 A≤15` |

The four scoped reports in `smx4g9qm5` and their small source artifacts were
read; the two new helper interfaces and an independent consumer were
recompiled at project root. [Replay index](checks/TotallyRealERHInterfaces/README.md).

**No part of that list should be mistaken for an unconditional global BDF
certificate, a complete K28 class-group computation in Lean, or a completed
rank theorem.**

## 5. Exact remaining formalization and verification gaps

1. **Axiom main proof.** The upstream repository pins Lean 4.36.0, compared
   to this VM's 4.33.1. Its complete main project was not rebuilt here, and
   its million-line mathematical development was not independently fully
   reviewed. A third-party build/axiom receipt is visible but is not equivalent
   to this project's kernel replay or a multi-checker mathematical review.
2. **The three literature axioms.** Their literal statements still need
   proofs with the allowed axiom set, or a different route avoiding them.
   Source-level fidelity is not their formal discharge.
3. **Continuation and reflection.** `hPZ` must identify the Hecke continuation
   with `(s−1)` times the **actual meromorphic** Dedekind continuation away
   from 1. The raw Mathlib `NumberField.dedekindZeta` is an `LSeries`, and
   may not be globally rewritten as that continuation. The gamma-completed
   functional equation must refer to the same continuation. The published
   mathematical Corollary 1.2 gives the ordinary mathematical argument, but
   reflection is explicitly outside the seven public kernel endpoints.
4. **Full BDF theorem and finite numeric input.** BDF itself and the
   discriminant/constants/prime-enumeration/interval sum need Lean proofs.
   The interval computation here is externally executed rigorous interval
   arithmetic, not a kernel certificate.
5. **Generation, matrices, and finite localization imports.** The complete
   ideal memberships and full `92618` ordinary (and `92606` localized) ranks
   must be imported by sound certificates. Existing Lean sparse certificates
   establish proper lower bounds only; a verified external rank receipt is
   not silently named a Lean proof. The finishing factor transport must hit
   the genuine `T.integer` objects, not a confused ordinary class rank.
6. **Kummer witness import.** Even valuations, local split conditions, the
   Artin/ray-character descent, and the 110/101 Frobenius computations that
   prove the true class-space `dim W=2` must be formalized. The exactness
   `ker(e mod2)=W`, not just `dim W=2`, is essential.
7. **Final assembly.** Once the actual `gS≤13` premise is discharged, use the
   already compiled `rank_elkies28_eq_28_of_localized_class13` and the lower
   bound. Until then the ledger status is **NOT YET**, and this report offers
   no target proof or disproof.

## 6. Reproduction and source map

From this project's repository root:

```sh
# Independent BDF interval evaluation + retained column coverage.
PYTHONPYCACHEPREFIX=.scratch/pycache \
  python3 research/elkies28-rank/checks/TotallyRealBDF/VerifyFactorBase.py
```

This uses no `bnfinit`, full unit/class search, Magma, or new large Lean
build. The full saved matrix and HNF receipts, when needed, are identified in
`checks/FullMatrix/README.md`; their resource costs and scope are explicit,
not hidden in a numerical example.

Small Lean replay logs are in `checks/TotallyRealERHInterfaces/`:

* `CriticalStrip.replay.log`;
* `LocalizedThirteen.replay.log`;
* `sources/CriticalStripCertificate.lean`;
* `sources/ERHGenerationApplication.lean`;
* `sources/LocalizedThirteenInterface.lean`;
* `sources/Consumer.lean`.

The earlier verified 54-module 26-place rebuild is retained as
`checks/PrimeFibreProgress/Checkpoint26/build.log`, with its explicit build
order and no extra axioms. `checks/RealSignClosure/Consumer.log` records the
conditional exact endpoint and only standard axioms. The local compiled cache
for dependent deltas is `.scratch/descent-export`; it is not a new upstream
Mathlib installation or a full Axiom build.

Primary references:

* Klagsbrun--Sherman--Weigandt, *The Elkies curve has rank 28 subject only to
  GRH*, https://arxiv.org/abs/1606.07178, including §4.2 and Remark 4.1.
* BDF small-generator explicit criterion, above.
* Axiom totally-real report and pinned repository, above.
* Milne, *Class Field Theory*, for all-place unramification:
  https://www.jmilne.org/math/CourseNotes/CFT.pdf.
* The primary averaged-Colmez and Brumer--Stark sources in §2, each with the
  exact theorem and version named rather than a secondhand generic claim.

## 7. Bottom line for collaboration

The new useful result is stronger than "the KSW relation matrix might work":
the BDF numerical condition and its final retained-factor-base completeness
have been independently replayed, and the exact localization/class and
real-sign steps have been distinguished. It is weaker than an unconditional
solution: the analytical premise and several explicit formalization packages
remain open.
