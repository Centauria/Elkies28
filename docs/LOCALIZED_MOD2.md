# Localized mod-two route B

## Scope and proof status

Open target: the original
`Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28`,
using only `propext`, `Classical.choice`, and `Quot.sound`.
The results below do **not** claim that this target is already proved.

Write `V0`, respectively `V`, for the actual square-class quotients of the
`smallPlaces`, respectively `fullPlaces`, `S`-integer class groups. Both are on
`FactorField`; this is not the original K28 ring until the existing ring
transport is applied.

## Integrated mathematics

* **B1, verified and built.** `proof/K28LocalizedDimensionBridge.lean` defines
  the genuine induced map `smallToFullModTwo : V0 →ₗ[ZMod 2] V`. Its
  surjectivity, the kernel identity to `largeRamifiedW`, and
  `finrank_V_add_two_eq_finrank_V0` use rank-nullity. Hence
  `classTorsionRank2_full_le_thirteen_of_small_le_fifteen` says
  `g(smallPlaces) ≤ 15 → g(fullPlaces) ≤ 13`.
  `proof/K28LocalizedDimensionAudit.lean` has strict `assert_axioms_only`
  assertions. Lead ran `lake build K28LocalizedDimensionAudit:elabArts` (RC 0).
  Commit `5957bd23` records this checkpoint.

* **B0, verified and committed in `f46452f3`; defect form in `bd032d54`.**
  `proof/K28RealSignClosure.lean` recovers the actual nonzero real pair-sign
  functional killing every rational-point Kummer image, and supplies the full
  26-fibre count. `proof/K28LocalizedRankEndpoint.lean` gives
  `g(fullPlaces) ≤ 13 → rank = 28`; `proof/K28LocalizedSmallEndpoint.lean` gives
  `g(smallPlaces) ≤ 15 → rank = 28`. The latter combines the real-sign input
  and the B1 kernel theorem. `K28LocalizedSmallEndpoint:elabArts` passed with
  `assert_axioms_only`, and the build log has no `sorryAx`. The original rank
  equality is still conditional on the actual class-group upper bound.

* **Character matrix logic, verified in `f8164ddd`.**
  `proof/K28LocalizedMod2Characters.lean` uses the actual K28-to-factor ring
  equivalence and `ClassGroup.extendedHom`. Each hypothesis
  `ordinaryPi (FullData.A.row i) = 0` gives the corresponding exact relation on
  genuine localized square-class characters. The collection of all actual row
  hypotheses then applies the existing `K28TwoLocal.ker_eq_Nrange`.
  `proof/K28LocalizedMod2Bound.lean` carries the literal evaluation defect
  `δ = dimension(ker(characterEvaluation))`; genuine small-prime vanishing plus
  rank of the `Nmod` restriction gives the conditional `15 + δ` bound. No
  integer surjectivity or Smith-completeness is assumed in this interface.

* **True prime localization, verified in `f8164ddd`.**
  `proof/K28LocalizedPrimeTransport.lean` constructs the actual transported
  prime at every ordinary index and proves `classGroupMk_extendedHom_small`.
  Therefore membership after transport in `smallPlaces` kills the associated
  localized square class. This is *not* a raw numeric-index equality.

## Localized principal relations: verified components

Commit `3decb14f` contains `proof/K28LocalizedTwoRowRelations.lean` and
`proof/K28LocalizedPrincipalRelations.lean`. Both whole-file Lean builds passed,
including `assert_axioms_only`; their logs are
`research/elkies28-rank/generation/localized-principal.stdout.log` and
`research/elkies28-rank/generation/localized-modular.stdout.log`.

The theorem `localized_principal_sum` proves the complete fractional-ideal
principal relation after transport to `smallPlaces`, without the full-ordinary
rows hypothesis. Evaluating it at an arbitrary actual F2 character is the
corresponding true relation. `row_relation_of_principal_modTwo` then isolates
the additional per-row inputs: injectivity of the selected prime family,
vanishing outside it (from localization or parity), and exact exponents modulo
two. `Amod_coordinate_of_principal_modTwo` produces a coordinate of the matrix
row equation without redefining generators or omitting the outside-support
condition.

Commit `d4b0b479` adds the independently checked non-scalar valuation atom in
`proof/K28LocalizedNonScalarPilot.lean`: for the actual `RelationInput` a,b at
row zero, the genuine prime at rational prime 16607/root 6359 has signed
numerator count one. All listed count_c1 terms needed there are literally
zero. The later `row0_keep_1917` and `row0_ordinaryPrime_cert` results supply
that prime's literal retained coordinate and genuine ordinary-prime equation.
They certify only this one entry, not the whole row-zero relation, its other
20 nonzero coordinates, or a general raw/retained index identity.

The scalar tail consists of all 15515 previously certified ordinary rows. The
current external selection log records rank 77103 at non-scalar source row
77102, hence proposes the prefix indices 0..77102. That output by itself does
not certify the joint rank or right kernel after adjoining the scalar tail.
`proof/K28SelectedRowReduction.lean` keeps the selected-to-full kernel inclusion
as an explicit mathematical input; neither the prefix semantic relations nor
this kernel certificate is currently proved by the external calculation.

The five minimum restrictions use retained indices 0, 5, 11, 14, 4899,
with the exception-table position 15 explicitly mapping to raw 4899. The
candidate columns of the 20-dimensional Nmod coefficients are 0, 1, 3, 4, 8.
Independently verified and committed in `d8b65774`,
`proof/K28SmallFiveMinor.lean` first equates the actual five retained rows to
an explicit 5-by-20 literal F2 matrix, then proves
`fiveMinor_det_one` and `five_le_rank_fiveRestriction`; all three results
satisfy `assert_axioms_only`. This is a matrix restriction, not independence
of the corresponding ordinary ideal classes.

The genuine five-prime semantics are now checked in three separately cached
proof modules: `proof/K28SmallFiveRaw.lean`, `proof/K28SmallFivePlaces.lean`,
and `proof/K28SmallFiveCertificate.lean`. They establish the literal keep/raw
identification, membership in the real K28 raw datum list, transport of each
maximal-order prime to the normalized factor ring, membership in the genuine
`smallPlaces` set, and the resulting zero localized class and zero character
coordinate. The fifth ideal is genuinely `column4899`, not the obsolete
`column4900` candidate. The short place transport uses explicit `qColumn` /
`thetaColumn` reductions, not a claim of `rawPrime` injectivity. All critical
results have passed strict `assert_axioms_only` checks; `five-places.stdout.log`
and `five-semantics.stdout.log` record successful checked builds.

`proof/K28LocalizedFiveEndpoint.lean` turns these actual place facts into the
real `five_nsCertificate`, via `smallPrimeColumnRestriction_nsCertificate`.
Its checked statements, with all auxiliary ordinary rows as explicit inputs,
are:

```lean
finrank_V0_le_fifteen_add_evaluationKernel_of_rows :
    (∀ i, ordinaryPi (FullData.A.row i) = 0) → g_S0 ≤ 15 + δ
rank_elkies28_le_twenty_eight_add_evaluationKernel_of_rows :
    (∀ i, ordinaryPi (FullData.A.row i) = 0) →
      Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point ≤ 28 + δ
rank_elkies28_of_rows_and_zero_evaluationKernel :
    (∀ i, ordinaryPi (FullData.A.row i) = 0) →
      LinearMap.ker characterEvaluation = ⊥ →
      Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28
```

Here `δ` is the real `Module.finrank (ZMod 2)` of the kernel of the genuine
small-localized `characterEvaluation`. The exact original point type is shown
in `research/elkies28-rank/generation/localized-five-endpoint.stdout.log`;
that build returned zero and all four results have only propext, choice and
quot.sound. No coefficient restriction or small-place label is left abstract
in this specialized boundary. The two remaining mathematical inputs are the
full genuine principal rows and δ=0; this component does not assert either.

Commit `a02b6a86` strengthens the non-scalar pilot: the selected certificate
is now proved equal to `rawPrime (1917 : Fin 92945)` by actual raw-list
membership and ideal-span equality. Its accepted raw principal exponent is
therefore exactly one at a real original prime column. Original raw labels
are still not identified with retained indices without a literal keep proof.

## Localized rows, the second obstruction, and ordinary generation

Commits `39d48361` and `7b9942ac` add the genuine localized-row and
original-curve defect interfaces. The first now allows each hypothesis
`Amod.mulVec (characterEvaluation χ) i = 0` directly, rather than first proving
an integral relation. Commit `bcfa56ce` composes this with the checked
five-prime certificate (commit `39d48361`) to give
`rank_elkies28_le_twenty_eight_add_evaluationKernel_of_localizedRows`
and the zero-kernel original-rank consumer in
`proof/K28LocalizedWeakEndpoint.lean`. These do not claim zero evaluation defect.

Commit `39d48361` also adds `proof/K28LocalizedObstruction.lean`. A nonzero
localized evaluation kernel produces a nonzero ordinary square-class character
which really does vanish at all transported `smallKPlaces`, and whose restriction
to every retained prime is zero. This is a formal obstruction dictionary, not
an elimination of the obstruction.

Commit `5f3d9afd` contains `proof/K28FirstRowRaw.lean`. Its kernel-checked
literal signed 21-entry raw CSR row uses nine actual small-prime transports and
reduces the row-zero evaluation to twelve explicit raw coordinates. Duplicate
rational fibres above 2 and 5 are handled without assuming raw-prime
injectivity. The lead-replayed `first_raw_sum` audit has standard three axioms.
This is not yet a certificate for the whole first non-scalar matrix row.

Commit `17c741d0` selectively ports the independently built ordinary lower bound
`twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber` from route-A commit
`fdd083f01d7d5d57a4dbafa43b730011173e3526`, using only the16 checked source
modules. Their path-aware Git blob hashes agree. The lower bound is genuine,
but none of the 22 square-root ideal classes has been supplied with a retained
class representative. Consequently it cannot be used to equate the ordinary
retained-prime image with the ambient ordinary square-class space. See
`research/elkies28-rank/generation/b5-explicit-torsion-image.md`.

Commit `ff0ebd5a` proves a correct nondefinitional square-class transport in
`proof/K28OrdinaryRankGeneration.lean`:
`characterEvaluation_ker_eq_bot_of_ordinaryModTwo_surjective` consumes genuine
surjectivity of `ordinaryPiModTwo ordinaryPrime`, lifts the supplied F2
coordinates to integers, and maps the resulting even difference through the
actual class-group extension and normalized-factor equivalence. The resulting
original-rank theorem retains both full ordinary rows and this genuine
ordinary square-generation input. The input is not inferred from two-rank
inequalities; a possible F2 ambient dimension 23 with a proper 20-dimensional
image is compatible with the inequalities that were unsuccessfully tried.

Commit `cbb64f6e` adds `proof/K28SelectedRowReduction.lean`. It reduces the
ordinary-row obligation to the first 77103 non-scalar rows and the scalar tail,
but the selected-kernel/full-kernel implication remains an explicit hypothesis.
This interface does not itself supply rank or kernel arithmetic. Commit
`426bf8a8` in `proof/K28CertifiedRowKernel.lean` separately applies the existing
rank circuit to the **actual** pivot/residual submatrix, not a prefix. It proves
`rank_ge_92618_certifiedRows`, `ker_R_eq_ker_Amod`, and therefore identifies the
selected and full binary kernels. No sparse elimination is redone.

`proof/K28CertifiedLocalizedRowEndpoint.lean` subsequently reduces the localized
row input to the certified non-scalar source rows. The 15515 established scalar
ordinary relations specialize at the actual source indices via
`ordinaryPi_A_allScalarRows`; this is not an assertion about character
injectivity. `certifiedLocalizedRowRelations_of_nonScalar` and
`rank_elkies28_of_nonScalar_and_ordinaryModTwo_surjective` expose the two genuine
arithmetic inputs remaining on this route. An external #eval source-data probe in
`research/elkies28-rank/generation/certified-row-kernel/ProbeRows.lean` found
92618 rows: 56541 below 77103, 27695 other non-scalar rows and 8382 scalar-tail
rows. This is not a Lean equality of row families, and this family is emphatically
not the prefix family. Any resulting kernel theorem must use its actual rows;
any ordinary relation reduction must recognize the scalar tail by source-row
value, not by selected-family index.

`proof/K28LocalizedSparseRow.lean` proves a reusable **decoded-row** consumer,
without requiring an ordinary integer relation. Its actual output is
`∀ χ, Amod.mulVec (characterEvaluation χ) i = 0`. The inputs are the literal
signed-CSR decode, an exact principal scaledRaw ideal norm, selected retained
primes identified with genuine datum ideals and valuations, finite selected
prime injectivity, and a complete norm-prime cover. Every other nonzero raw
entry must have an actual small-rational-fibre witness; being dropped by `keep`
is not a cancellation proof. The ordinary principal relation is used only after
those facts, directly in the localized mod-two character evaluation. The whole
module and its six strict assertions passed independently, with only the
standard three axioms. These are theorem-level inputs, not hidden assumptions
that a whole family of rows has already been certified. No per-row arithmetic
for the remaining certified family is inferred from this construction.
`proof/K28LocalizedRawRelations.lean` also audits the genuine principal-valuation
and raw-datum transport APIs, including the leading-coefficient correction.
`proof/K28LocalizedFiniteSparseSupport.lean` further reduces the outside-support
check to entries in the decoded CSR list. It proves that a nonzero lookup
produces an actual list entry. Each entry must be either a selected retained
raw coordinate or carry a real `below (rawPrime c)` small-prime witness.
This avoids a 92945-way case enumeration but leaves every datum, valuation,
norm and coefficient obligation explicit. All three declarations passed the
lead's complete replay and standard-three-axiom assertions; no instance of
this construction for the remaining certified family is thereby supplied.

A bounded data pilot in `research/elkies28-rank/generation/row-cert-data/`
examined only source rows 0 and 1 by their actual literal CSR data, with row 0
as a positive control. For row 1 it found 23 signed raw entries, comprising ten
SmallNine entries and thirteen selected retained datums, including raw 51875
mapping to retained 51866. Its independent exact Python replay returned zero.
The lead also directly proved the two exact algebraic norms and their ideal
absolute norms in Lean: `IntegerLiteralsProbe.lean` passed with the standard
three axioms. Its complete row-1 norm factorization includes the small-other
prime 3, exponent 3 at 19, and thirteen larger selected primes; its residual
cofactor is one. These facts do not themselves prove a row relation, identify a
Krylov index with a source matrix row, or discharge the global generation
obligation. `proof/K28LocalizedRowOne.lean` subsequently completed the whole
source matrix row using those data. The lead replay returned
`ROW_ONE_LEAD_RC=0`; `localizedRowOne` proves
`∀ χ, Amod.mulVec (characterEvaluation χ) 1 = 0` with only the standard three
axioms. This is a second genuine localized non-scalar row relation, not
ordinary square generation or proof of the remaining certified family.
`proof/K28PilotCertifiedRowIndices.lean` additionally proves that certified
positions 11730 and 57766 select source rows 0 and 1 respectively, and
`proof/K28PilotLocalizedRows.lean` proves the localized equations at those
actual selected positions. Their complete lead replays returned zero, with the
standard (or weaker pure literal) axiom sets. This is an actual two-member
certificate for the certified family, not a claim for its other members.

The bounded next-row pilot in `research/elkies28-rank/generation/row-batch/`
then examined actual source row 2: 23 nonzero raw CSR entries, of which nine
are actual SmallNine fibres and fourteen are selected datums. Its selected
coefficients and valuations are all one; raw/retained offsets include
56406→56388, 63083→63043 and 70561→70476. Exact data/script validation and a
source-renderer byte check passed independently. The lead's full replay of
`proof/K28LocalizedNextRow.lean` returns `THIRD_ROW_LEAD_RC=0`; four strict
assertions pass, with only the standard three axioms (pure literal index
assertions use fewer). It proves `localizedNextRow` for source row 2,
`certifiedRow (4720 : Fin 92618) = 2`, and `localizedNextRow_at_certifiedIndex`.
Rows 3–9 were not attempted; only the three concrete indices are collected by
the new `proof/K28PilotThreeRows.lean`, with no universal-family claim.

The first genuine residual-side example is now formalized in
[proof/K28LocalizedResidualRow.lean](../proof/K28LocalizedResidualRow.lean).
It is source row 34672 at the literal position `certifiedRow 83418`, with twenty
raw entries: eight genuine SmallNine fibres and twelve selected datum plants.
The explicit source relation `localizedResidualRowZero`, its certified-index
transport, the literal index computation, and the three `Fin 4` case wrappers in
[proof/K28PilotFourRows.lean](../proof/K28PilotFourRows.lean) passed lead replay.
The registered build returned 0 in 186828 ms and all seven axiom assertions
passed; [the receipt](../research/elkies28-rank/generation/residual-row-zero/registered-build.result.txt)
retains this result. The first selected valuation is two, and the full norm
product is used. Altogether only four positions, 11730, 57766, 4720, and 83418,
are covered; neither the other non-scalar relations nor square generation is
thereby proved.

A second residual-side example is now independently verified in
[proof/K28ResidualRow109300.lean](../proof/K28ResidualRow109300.lean). It selects
source row 109300 at literal `certifiedRow (83436 : Fin 92618)`, equivalently
residual slot 18. The exact signed algebraic norm is negative; its ideal
absolute norm is positive. The 23 nonzero CSR entries consist of 14 genuine
selected datums and nine actual SmallNine fibres. All 14 selected exponents and
signed coefficients are one. Raw 47066 maps to retained 47062 via the real
literal `FullData.keep` computation. Lead replayed the whole fixed source in
85096 ms with return code 0 and the reported source hash. All four strict
axiom assertions use `[propext, Classical.choice, Quot.sound]`, with the pure
literal index computation using only `[propext, Quot.sound]`. See
[the receipt](../research/elkies28-rank/generation/residual-row-109300/lead-replay-result.txt)
and [lead compiler output](../research/elkies28-rank/generation/residual-row-109300/lead-replay.stdout.log).
This adds one more exact example, not a theorem for the other residual or
pivot rows and not ordinary mod-square generation. The completed source-row
positions now total five: 0, 1, 2, 34672 and 109300.

A further independently replayed residual-side example is
[proof/K28ResidualRow31408.lean](../proof/K28ResidualRow31408.lean).
It proves the actual source row 31408 and the literal identity
`certifiedRow (83419 : Fin 92618) = 31408`, corresponding to residual slot 1.
The 21 nonzero CSR entries are 11 selected datums and ten real SmallNine
fibres; all selected coefficients and raw valuations are one. Its algebraic
norm is negative, while the ideal absolute norm is positive. The actual keep
maps include `56844 ↦ 56822` and `86406 ↦ 86182`. No global raw-prime
injectivity or raw=retained identity is used.

The lead's whole-file replay returned 0 in 124846 ms, with source SHA-256
`5ac0bfb17faabfe16327fe6d859ec4ad2839b26bfcf3ea0a2787bb9609ef57fb`.
The isolated input replay reconstructs exactly the same production source.
The registered build returned 0 in 131390 ms. All four strict axiom audits
passed; the literal index assertion uses only `propext` and `Quot.sound`.
Receipts are [direct replay](../research/elkies28-rank/generation/residual-row-31408/lead-replay-result.txt),
[exact input replay](../research/elkies28-rank/generation/residual-row-31408/lead-input-validation.result.txt),
and [registered build](../research/elkies28-rank/generation/residual-row-31408/registered-build.result.txt).
There are now six proved source-row examples, namely 0, 1, 2, 34672, 109300
and 31408. This remains a finite subset of the required non-scalar rows; the
remaining ordinary modulo-square generation or zero localized defect is not
supplied.

The seventh source-row example is
[proof/K28ResidualRow89675.lean](../proof/K28ResidualRow89675.lean).
The actual relation is at source 89675, with literal certified position
`certifiedRow (83421 : Fin 92618) = 89675` (residual slot 3). Its 21 nonzero
CSR entries comprise 13 selected datum primes and eight actual SmallNine
fibres. Each selected coefficient and raw principal valuation equals one;
the algebraic norm and ideal absolute norm are positive here. The genuine keep
mapping has `46029 ↦ 46025`; no general raw=retained assumption is used.
Every other support entry is assigned its actual small rational below-prime.

Lead read the whole source and independently replayed it with return code 0 in
80205 ms. The source SHA-256 is
`1ca7dd35f6f379a485fabe7e2435a587f11738d1aa6a318372e34d3f6e9f7a31`.
The isolated input replay regenerates the complete production source byte for
byte without modifying the original. The registered build returned 0 in
94066 ms. All four strict axiom audits pass; the pure literal index uses only
`propext` and `Quot.sound`. See
[direct replay](../research/elkies28-rank/generation/residual-row-89675/lead-replay-result.txt),
[input replay](../research/elkies28-rank/generation/residual-row-89675/lead-input-validation.result.txt),
and [registered build](../research/elkies28-rank/generation/residual-row-89675/registered-build.result.txt).
The [seven-position wrapper](../proof/K28PilotSevenRows.lean) records exactly
the known indices 11730, 57766, 4720, 83418, 83436, 83419 and 83421.
It does not discharge any other certified row or either final arithmetic input.

## Uniform raw-CSR principal relations

[proof/K28UniformCSRPrincipalRelations.lean](../proof/K28UniformCSRPrincipalRelations.lean)
now proves a compact relation interface directly on raw CSR coordinates. It does
not enumerate retained coordinates and does not assume `rawPrime` or selected
actual-prime injectivity. Only injectivity of `RootCert.original`, necessary for
reindexing the decoded finite sum, is required. The actual identification
`rawPrime cert.original = primeOfCert cert` remains indispensable: a root label
or an original-coordinate index alone does not identify the stored column's
prime ideal. Such an identification can still be supplied by the genuine
raw-data/ofDatum membership proofs and `primeOfCert_certOfDatum`.

The main exported statement is
`Amod_mulVec_characterEvaluation_of_rootCert_mapDomain`, concluding
`Amod.mulVec (characterEvaluation χ) i = 0`. It uses the actual universal
principal relation and actual Kummer uniqueness, with the literal CSR decode,
ideal absolute norm, nondivisibility/root-congruence and norm-prime-cover data.
Selected prime coefficients are accumulated with `Finsupp.mapDomain` **before**
reducing modulo two. Consequently duplicate actual primes are handled by fibre
sums; per-index coefficient equality alone is not sufficient for this aggregate
condition. Every nonzero unselected decoded entry must carry a genuine
`SmallRawCoordinate` below-prime/small-rational certificate. A zero decoded
coefficient is vanishing arithmetic, not a claim that a deleted prime class is
zero in the ordinary class group.

The lead independently replayed the full 276-line source with return code 0 in
20236 ms and then performed the registered build, which returned 0 in 31353 ms.
The source SHA-256 is
`BF01FC7E39192946133E45B568CA077693A45110263953BCD78551C5CAE73703`.
All seven strict axiom assertions contain only
`[propext, Classical.choice, Quot.sound]`. See
[the review](../research/elkies28-rank/generation/uniform-csr-principal/STATUS.md),
[direct replay](../research/elkies28-rank/generation/uniform-csr-principal/lead-replay.stdout.log),
and [registered receipt](../research/elkies28-rank/generation/uniform-csr-principal/registered-build.result.txt).
This is a verified B4 semantic simplification, not completion of all row
relations or of ordinary modulo-square generation.

The prescribed fresh registered build for the four-row wrapper is also
recorded in
[registered-build-verified-result.txt](../research/elkies28-rank/generation/residual-row-zero/registered-build-verified-result.txt):
return code 0, elapsed 14240 ms, matching SHA-256 for its source. The large
dependency-transcript log is intentionally untracked; selected independently
checked declarations and signatures are preserved in the scoped logs.

The subsequent exact bounded pair computation is independently replayed in
[batch-pairs-flat/VERIFICATION.md](../research/elkies28-rank/generation/short-class-representation/batch-pairs-flat/VERIFICATION.md).
It covers all 231 unordered pairs of the 22 short ideals. Every literal
left/right square and norm, exact product/reduction identity and factor-back
guard was checked; none of the 231 reduced ideals returned a complete
factor-back identity with the experiment's explicit `200441` cutoff parameter.
Lead ran an additional independent audit of all 231 status files and simple external checks. This is neither proof of
nonmembership nor a positive retained representative. Invalid earlier GP
probes, which had missing literal ideal inputs or parser failures, were not
used as arithmetic evidence and are not committed as accepted candidates.

The [short-pair source review](../research/elkies28-rank/generation/short-pair-obstruction.md)
identifies the remaining exact group-theoretic obstruction. The 22 short
inputs are classes in `C[2]` and establish only `dim C[2] ≥ 20`; their
quadratic-residue detector acts on field square classes, not on `C/2C`
characters. Pair-class membership requires a basepoint per connected graph
component before it can establish direct class membership. Twenty independent
pair images inside the retained range still imply only `dim range = 20`, not
surjectivity without an ambient dimension≤20 or a whole-square-class coverage
condition. These are genuine precision reductions, not solved generation.

The first short-ideal representative search has also been retained as an honest
bounded B5 artifact in `research/elkies28-rank/generation/short-class-representation/`.
For `shortIdeal 0` it proves externally the ideal identity
`I = R P(137,130) P(263,37) P(643,274) P(33647,10680)`, where the four ideals
are actual ordinary retained primes 38,58,127,3550 (with translated roots).
The checked colon equals a product only after verifying *both* inclusions and
an exact norm drop; the strengthened replay additionally checks closure under
all maximal-order multiplications. The actual identity distinguishes ordinary
K28 arithmetic from any normalized-FactorField class-group comparison. Its
initial principal-candidate search was negative for the 26 nonzero `[-1,1]^3`
lattice vectors. This was never a nonprincipality proof. A later repository-local
GP 2.17.3 runtime, with no system installation, reached exact literal ideal
checks and reduction identities. The guarded first-index replay is recorded in
`research/elkies28-rank/generation/short-class-representation/GP_REPLAY.md`,
including the tested fatal guard; it leaves the reduced ideal incompletely
factored with its chosen cutoff parameter and supplies no representative.

**Interpretation correction.** The literal `200440` in the BDF work is not the
maximum underlying rational prime of the retained family. Already the
independently verified row `109300` contains a retained root over `573863`,
row `89675` contains one over `560827`, and row `31408` contains one over
`1110349`. Thus older bounded GP
runs were not tests of all possible retained representatives. The present
external cutoff audit reconstructs a larger actual maximum (`1202629`) and
covers all 92,945 raw rows, the keep/inverse bijection, all 307 deleted rows
and the 17 retained special columns. The isolated lead replay returned 0 in
29.656 seconds, comparing byte-identical semantics controls, source hashes and
all 92,621 retained-Datum labels; the producer source was unchanged. For
root-labelled rows, the genuine `Datum.primeIdeal_absNorm` result gives the
degree-one absolute norm `p`; the 17 special columns have lower below-prime
bound 48463 and are not assigned unsupported norms. This is independently
replayed **external source-data arithmetic**, not a new Lean universal bound.
See [the cutoff report and its limitations](../research/elkies28-rank/generation/retained-cutoff-audit/README.md).
No earlier GP negative was used in a Lean proof.

The bounded GP all-22 batch was independently regenerated and replayed by the
lead in a separate output slot. Its actual 3656 ms replay gave completion
marker 23, successful literal square, ideal norm and extended-reduction
checks for all 22, and **0/22** fully cleared reduced ideals. Inputs were
checked by exact multiplication-tensor and resultant norm calculations. The
canonical GP output paths are repository-relative; no runtime binary is
committed. These are external arithmetic results, not Lean proof or a claim of
nonmembership. In particular, this provides neither a retained
representative nor an upper bound for ordinary square-class generation.

At the audited cutoff, one bounded GP run of the 231 short-ideal pairs was
independently regenerated and replayed by the lead, with 2 GiB address limit,
240-second process limit and all literal square/norm/reduction guards. It used
`1202630` as the `idealfactor` argument, but small HNF-input controls exposed
an input-form discrepancy with the strict-only reading of the PARI manual.
Therefore validity comes from exact factorback, explicit prime-degree/norm
and bound guards, and exact retained-Datum labels—not from `lim` alone.
All 231 pairs had `factorback=0`; **0 representatives** resulted. This bounded
single-reduction outcome is not nonmembership, not a class-generation bound,
and not a Lean theorem. See also
[the GP input-semantic controls](../research/elkies28-rank/generation/retained-cutoff-audit/idealfactor-semantics.md)
and [the independent GP lead receipt](../research/elkies28-rank/generation/retained-cutoff-audit/lead-gp-replay-result.json).

The bounded computation in
`research/elkies28-rank/generation/short-class-discovery/` checked exact norms
from the actual `(1,theta,eta)` basis for all 22 ordinary square-root ideals and
compared them with a polynomial resultant. None of the ideal norms had a complete
factorization under the stated trial division and Pollard-rho bounds. This screens
out these simple membership certificates for the present calculation only. It
does not prove that a class is outside the retained image. The zero-residue data
is not an ideal product identity, and no unresolved cofactor is called prime.
The external replay of `report.py` returned zero; no new Lean theorem or axiom
is claimed by this discovery.

## A four-row raw-RootCert batch

[proof/K28ResidualRowBatchOne.lean](../proof/K28ResidualRowBatchOne.lean)
proves four additional genuine localized relations, using the uniform
prime-fibre aggregation theorem rather than the retained-coordinate
presentation:

| residual slot | actual source row | certified position | selected roots | SmallNine entries | norm sign |
|---:|---:|---:|---:|---:|---:|
| 19 | 100165 | 83437 | 12 | 9 | −1 |
| 20 | 67279 | 83438 | 12 | 9 | +1 |
| 21 | 62450 | 83439 | 11 | 10 | +1 |
| 22 | 86721 | 83440 | 12 | 9 | +1 |

Each relation has the real form `Amod.mulVec (characterEvaluation χ) source = 0`.
The code verifies each `rawData.get` literal datum identity, actual raw-prime
identification, signed norm, root congruence, valuation, fibre-aggregated parity
and exceptional small-prime exclusion. `finiteExponents` combines integer
coefficients before reduction to F₂; no global raw-prime injectivity or
retained-coordinate enumeration is assumed.

The lead independently replayed the whole 1467-line source with return code 0
in 282410 ms, source SHA-256
`9f69b79d7d6f01a9e939dd5ff657b4c365b43bc1d69ac9514c094495ef996232`.
All 12 `assert_axioms_only` checks passed; the four index computations use only
`[propext, Quot.sound]`. The independently run bounded producer `--check`
regenerated identical source bytes without changing the production file.
Receipts are [lean replay](../research/elkies28-rank/generation/residual-row-batch-one/lead-replay-result.txt)
and [data replay](../research/elkies28-rank/generation/residual-row-batch-one/lead-data-replay-result.txt).

There are now eleven distinct proved certified positions. They are collected
in [proof/K28PilotElevenRows.lean](../proof/K28PilotElevenRows.lean), whose
independent replay also returned 0 with all three standard-three-axiom audits.
This is still just eleven finite cases of the selected non-scalar family, not
the full relation input or a solution to ordinary mod-square generation.

## Further verified residual batches and nineteen explicit positions

[proof/K28ResidualRowBatchTwo.lean](../proof/K28ResidualRowBatchTwo.lean) proves
localized relations for sources 38399, 39369, 73163 and 110028 at literal
positions 83441--83444 (residual slots 23--26). Their CSR-entry counts and
selected-root counts are 21/13, 20/12, 20/11 and 22/13 respectively; all four
algebraic norms are positive. The lead independently replayed the full source
with return code 0 in 318915 ms, and independently regenerated its byte-identical
source with the bounded producer. Its source SHA-256 is
`877f1607ce9ee00171457c9308605faf1265753a2dc41537c0190bbe6b169c23`.
All 12 strict axiom assertions passed; the pure literal-index computations use
only `propext` and `Quot.sound`.

[proof/K28ResidualRowBatchThree.lean](../proof/K28ResidualRowBatchThree.lean)
proves the corresponding four relations at slots 27--30:

| actual source | literal certified position | CSR entries | selected roots | norm sign |
|---:|---:|---:|---:|---:|
| 84352 | 83445 | 20 | 11 | +1 |
| 105124 | 83446 | 22 | 13 | −1 |
| 99399 | 83447 | 21 | 13 | +1 |
| 32615 | 83448 | 21 | 13 | −1 |

Its lead replay returned 0 in 416532 ms on source SHA-256
`c96379a4e87729d9a879e650465a7f46993ca4fe459b1993bf75dc46f1384e73`, with all
12 strict axiom assertions. Actual raw-data identifications, valuations, prime
fibre aggregation, signed norm, root nondivisibility and SmallNine fibres are
all proved in Lean. The bounded source reconstruction returned `check-pass`.

[proof/K28PilotFifteenRows.lean](../proof/K28PilotFifteenRows.lean) and
[proof/K28PilotNineteenRows.lean](../proof/K28PilotNineteenRows.lean) collect
exactly those 15 and 19 literal positions. The respective direct replays both
returned 0 (20057 ms and 21242 ms) and all three axiom assertions in each file
passed. The registered batch-two/fifteen build returned 0 in 354007 ms; the
registered batch-three/nineteen build also returned 0. The latter wrapper has
source SHA-256 `9E796BB97B6ED1E88AEF7D2D984E482FC070819E4D0460530FDFA38447974BF3`.
These are only nineteen finite cases, not a proof for any other certified
non-scalar source and not ordinary modulo-square generation.

## Batch four: parity cases and twenty-three positions

Four further genuine localized relations are proved in
[proof/K28ResidualRowBatchFour.lean](../proof/K28ResidualRowBatchFour.lean):
source 70298 at position 83449, 56179 at 83452, 38939 at 83453, and 124919 at
83454, from literal residual slots 31, 34, 35, 36. CSR-entry / selected-root
counts are 19/11, 21/12, 21/12 and 24/13. Algebraic norm signs are +1, +1, +1
and −1. In particular, source 56179 has signed coefficient −1 at the second
selected root with raw valuation two, while source 124919 has a negative
algebraic norm and nonnegative selected coefficients. These distinctions are
proved by the exact rational root/valuation certificates, not inferred from
an all-one template.

The independent data replay regenerated identical source bytes. Separate
`discover.py --check` passed reproducibly for the bounded literal slots
31--63 (33 inspected slots including slot 31), without renaming those slots
as universal certified relations. The full-file lead Lean replay returned 0
in 475098 ms, with unchanged source SHA-256
`8765e92fc1bc72de95dcaf9c323f2d2a1b101da4cd48e0f4ce069e4015312058`.
All 12 strict axiom audits passed. The wrapper
[proof/K28PilotTwentyThreeRows.lean](../proof/K28PilotTwentyThreeRows.lean)
contains exactly the 19 earlier positions followed by these four; its direct
replay returned 0 in 27063 ms with source SHA-256
`54018E40B34E15CD673975970F2001488714F403905E9BCFEC8D3EECAD61F565`.
All three wrapper assertions passed. This is twenty-three specific positions,
not completion of the certified family and not a modulo-square generation proof.

## Batch five and twenty-seven explicitly proved positions

Four additional genuine localized equations are found in
[proof/K28ResidualRowBatchFive.lean](../proof/K28ResidualRowBatchFive.lean):
`125816 ↦ 83455` from residual slot 37, `31132 ↦ 83456` from slot 38,
`94637 ↦ 83457` from slot 39, and `111209 ↦ 83458` from slot 40.
The source-to-certificate identities are checked by the Lean kernel from the
literal packed residual data. Every source is explicitly proved to be below
the non-scalar cutoff 133640.

The respective CSR-entry / selected-root / small-prime-entry counts are
21/11/10, 20/12/8, 23/14/9 and 21/11/10. Algebraic norm signs are −, +, − and
−. Each raw source entry is covered: every selected entry has a genuine
`rawData`/`ofDatum` identity, and every remaining nonzero coordinate has an
actual rational prime below certificate in `SmallNine`. This includes
non-scalar coordinates outside the retained projection; their localized
vanishing is not inferred by deleting a column or asserting principal ideals
to have trivial classes.

Each row's finite family of selected prime ideals is proved injective using
distinct rational absolute norms. The aggregate parity uses `finiteExponents`
with `Finsupp.mapDomain` before reduction modulo two, not an assumption of
global `rawPrime` injectivity. The complete signed norms, positive absolute
ideal norms, root congruences, norm factorizations and actual selected
raw-prime identities are certified in Lean. The external
`generate.py --check` independently rebuilt identical source bytes with
Python 3.12.14, but is not used as a mathematical proof.

The lead's independent whole-file compilation returned 0 in 249585.523 ms,
with unchanged source SHA-256
`94989621DF4CE15B43781E87BA9A28A023E524BAE799819AA1A45FD9E41FD4F6`.
All twelve exported direct/bridge/transported results passed their explicit
axiom assertions. Direct and transported relation statements use
`[propext, Classical.choice, Quot.sound]`; literal numerical bridges use
`[propext, Quot.sound]`.

[proof/K28PilotTwentySevenRows.lean](../proof/K28PilotTwentySevenRows.lean)
restricts its conclusions to exactly the 23 earlier certified positions
followed by these four. This is genuine arithmetic progress for B4, but not
the full certified non-scalar family, ordinary modulo-square generation, or a
vanishing evaluation kernel. The remaining global arithmetic inputs are
unchanged.

## Batch six and thirty-one exact positions: completed pilot checkpoint

[proof/K28ResidualRowBatchSix.lean](../proof/K28ResidualRowBatchSix.lean)
verifies three new non-scalar localized relations and one existing scalar-tail
case, together with their literal selected-position transports:

- source 47998 at position 83459 (residual slot 41);
- source 32431 at position 83460 (slot 42);
- source 138691 at position 83461 (slot 43, a genuine scalar-tail row);
- source 70985 at position 83462 (slot 44).

The non-scalar proofs use the actual `rawData`, `RootCert`, norm, outside
SmallNine and fibre-aggregate semantics of the preceding batches.  Slot 43
must not be forced into a non-scalar `/hr` interface: it instead consumes
`K28ScalarFactorization.ordinaryPi_A_allScalarRows 138691` and the genuine
single-row character-evaluation bridge.

The source SHA-256 is
`42B83F5D8010DA210C9EF6B06D3988CADF745115A8332F233C0FC2607A484B37`.
The lead's direct whole-file replay returned 0 in 197121.2632 ms, and the
registered build of this batch and the following wrapper returned 0 in
180302.334 ms.  All twelve direct/literal/transported assertions passed:
direct and transported relations use only
`[propext, Classical.choice, Quot.sound]`; literal indices use only
`[propext, Quot.sound]`.

[proof/K28PilotThirtyOneRows.lean](../proof/K28PilotThirtyOneRows.lean)
proves its two range-restricted statements for exactly these four positions
appended to the earlier 27, using `Fin.append` and `Fin.addCases`.  It does not
assert that every one of the 31 source rows is non-scalar.  This checkpoint
preserves 30 explicit non-scalar cases and the independently classified scalar
case; it is not the whole selected family, modulo-square generation, a zero
localized kernel, or the original rank theorem.

The small row batches are retained as independently verified semantics and
cross-checks.  Before expanding this batch-and-wrapper process further, the
next integration will evaluate the independently available full non-scalar
ordinary-relation source and its audited aggregate.  Any stronger full-row
statement remains pending until that source and its import have actually been
verified in this project.

## Root-certificate structural transport and a bounded raw lookup

The new module [proof/K28RootDatumAdapter.lean](../proof/K28RootDatumAdapter.lean)
proceeds from an arbitrary genuine `RootCert`, not a numerical prime label. Its
`toDatum` preserves the supplied primality, polynomial root,
conductor/exponent, original-model and translated-root information. It proves
that `certOfDatum (toDatum c) c.original.isLt = c` and that
`primeOfCert c = (toDatum c).primeIdeal`, the latter an equality of actual
maximal-order prime ideals, not just coincident rational labels.

The explicit integer-residue casting uses `ZMod.intCast_zmod_cast`; the two
polynomial evaluation definitions are also genuinely identified. The proof of
round-trip equality unfolds the constructor before congruence, rather than
trying to eliminate a dependent finite root through its own cast. All three
strict assertions in the independent replay use only
`[propext, Classical.choice, Quot.sound]`.

The separately replayed
[RootCertificateLookupProbe.lean](../research/elkies28-rank/generation/root-certificate-lookup/RootCertificateLookupProbe.lean)
identifies the actual compact certificate at raw 92942 with
`certOfDatum K28Z045.datum525`. Membership of that exact datum is proved at
C464 entry 142 and transported through T00N058, T01N007 and T02N000 to the
full `rawData`. Consequently `rawPrime 92942 = primeOfCert cert92942`; the
underlying prime is `1202629`. All five strict assertions in that bounded
probe also use only the three standard axioms.

This is a reusable single-certificate bridge and a concrete raw-list control.
It does **not** yet prove the complete family-wide map from all 92928 compact
certificate indices to their rawData/Datum locations, and does not identify
the 17 special columns as root certificates. It supplies neither all remaining
localized row relations nor ordinary modulo-square generation.

## Independently replayed complete factorization of the residual ideal

A further external arithmetic experiment was run on the exact residual ideal
`R0` remaining after the four retained factors were stripped from `shortIdeal 0`.
The initial inspection loop had an actual GP syntax error and was rejected;
the correction only braces the existing `for`/`if` bodies and redirects output
paths. The lead then independently reran the complete corrected script in a
separate output directory and used the zero-GP reconciler.

The complete factorization has 13 factors. `idealfactorback(nf,F0)=R0` held.
Each factor's actual ideal norm, exponent and rational-prime vector matched
raw GP output, serialized data and the reconciled row. The independently
recomputed exponent-weighted norm product is
`741934510046105573509821347925098690503754815144901758384085026129920000`,
equal to the exact previously replayed norm of `R0`.

The detailed table is in the independently generated
[factor-reconciliation.txt](../research/elkies28-rank/generation/short-class-residual-factor/lead-replay/factor-reconciliation.txt).
There are inertia-degree-two factors above 7, 11 and 13, and two degree-one
factors at the much larger rational primes `159846942003696835621259` and
`61742465429062365078598589`. Hence this particular reduction is not wholly
supported on retained degree-one primes. The known obstruction stops the
subsequent retained-label lookup; no labels are invented. This is a complete
external factorization and an accurate negative result for this candidate,
not a nonprincipality, nonmembership or ordinary-generation theorem.

## Bounded negative experiments and a rejected inference

The corrected script in
`research/elkies28-rank/generation/restricted-coordinate-generation/emit_certificate.py`
now parses each underscore-separated Lean hexadecimal numeral as one integer.
Its independent identity-minor regression passes, and the first twenty retained
coordinates of the real Nmod restriction have rank eight. The incorrect draft
based on the old decoder was removed; this is external negative discovery, not
ordinary class independence or ordinary modulo-square generation.

A corrected, single GP experiment on three literal ordinary maximal-order ideals
associated with the large ramified subjects verified their `(p,θ-r)` forms and
exact extended-reduction identities. All three exact factorback comparisons
failed. Two reductions returned the original large-norm ideals and the third had
only partial factors at 2 and 3. Reproduction and raw output are in
`research/elkies28-rank/generation/large-ramified-reductions/`. This is not a
nonmembership, evaluation-kernel, or generation conclusion.

The historical source at
`845543ff^:research/elkies28-rank/checks/PariQuotientCertification/Report.md`
was reviewed explicitly. It reports no K28 `bnfcertify(...,1)` result, no K28
ordinary quotient and no ordinary square-class rank upper bound. As written, a
flag-1 certificate would still require the unconditional Zimmert prime coverage;
no such K28 certificate was performed. See
`research/elkies28-rank/generation/historical-pari-quotient/Report.md` and
`research/elkies28-rank/generation/pari-quotient-review/FINDINGS.md`.

One attempted new dimension inference was also wrong: an upper bound on the
ordinary ambient square-class dimension does not give a lower bound on the
retained ordinaryPiModTwo range. A zero-map countermodel is immediate; even a
proper19-dimensional range of a20-dimensional ambient space is allowed. The
unverified draft was removed and is not registered. No spurious implication
from ambient upper bounds, two-torsion lower bounds, or nullity20 is used.
See `research/elkies28-rank/generation/rejected-ordinary-dimension-reductions.md`.

## Real-place theorem audit and exact zero-column semantics

The registered `lake build K28QuadraticInfinity:leanArts` returned zero and
ended `Build completed successfully (29473 jobs)`; the count includes the
registered dependency graph. Its target
[proof/K28QuadraticInfinity.lean](../proof/K28QuadraticInfinity.lean) proves
`K28Backward.galoisQZOfClassCharacter_complexConj`: for any ordinary ideal-class
character into `Multiplicative New.QZ`, its induced Galois character kills every
complex conjugation. The proof uses a prescribed real sign and the complete
principal-idele sign law, so it already supplies this real-place restriction.
The subsequent small
[infinity-character audit](../research/elkies28-rank/generation/infinity-character-audit.stdout.log)
returned zero in 13713 ms, printing the exact generic signature and
`[propext, Classical.choice, Quot.sound]` only. This validates a condition already
present in the obstruction dictionary; it does **not** establish kernel vanishing,
ordinary square generation, or the final rank.

The existing [proof/K28RetainedColumns.lean](../proof/K28RetainedColumns.lean)
is exactly about actual signed-integer CSR rows. It proves that 307 original
columns vanish on all 149155 such rows, and conversely enumerates every such
zero column; every real raw row is the zero extension of the retained matrix.
This is an integral zero-column statement, stronger than a mod-two support
statement. It still says nothing by itself about the ideal classes attached to
those original columns. No class-zero assumption or global raw-equals-retained
index identity is inferred. In particular, the genuine ordinary modulo-square
generation input and the remaining certified localized relations stay open.

## Quadratic fixed-field radicals and the support gap

The new production module
[proof/K28QuadraticFixedField.lean](../proof/K28QuadraticFixedField.lean)
proves `Elkies28.QuadraticRepresentation.exists_kummer_radical_of_nontrivial`.
For every ordinary embedded number field and nontrivial quadratic ideal-class
character, it produces `α : classQuadraticH κ` and `a : K` whose image is
`α^(finrank K (classQuadraticH κ))` (this dimension is already two), with
`K⟮α⟯ = ⊤`. The proof uses the existing ordinary fixed field, its proved degree
two, the cyclic quadratic Kummer construction, and the primitive root `−1`.
It introduces no retained-prime generation, class-number, or bounded-unit input.

The lead's complete-file replay returned zero in 19315 ms, printing the exact
signature and only `[propext, Classical.choice, Quot.sound]`; the receipt is
[the fixed-field replay](../research/elkies28-rank/generation/quadratic-fixed-field/lead-replay-result.txt).
The `classQuadraticH` dependency was also registered and built successfully.
This validates a genuine algebraic step beyond the previously conditional
ordinary quadratic obstructor: it supplies a radical in the actual fixed field,
not an assumed quadratic extension or a new arithmetic axiom.

The following consequences are **not** claimed by this component: identification
of the ordinary Galois character with `New.quadQZChar`, local parity outside a
specified finite support, total positivity of a unit representative, ordinary
`≤20`, `≤23`, or `≤26` bounds, localized evaluation-kernel vanishing, or the
original rank theorem. In particular, even valuations away from `S` need not
make a square-class representative an `S`-unit: a square root of the correction
ideal may have nontrivial class. The ambient even-valuation square-class theory
retains an ideal-class torsion term. The review
[supported quadratic characters](../research/elkies28-rank/generation/supported-quadratic-character-review.md)
distinguishes these exact obligations. Any positivity formula over the 26 bad
primes is consequently a bound on a unit part only, not for the whole ordinary
class group. Subsequent character/support identification must retain that fact.

That missing character identification was subsequently completed and independently
validated in
[proof/K28QuadraticRepresentation.lean](../proof/K28QuadraticRepresentation.lean).
`K28Backward.exists_kummer_radical_of_nontrivial` produces a unit-valued `a :
Kˣ`, with the radical-squared identity and prescribed quadratic fixed field.
Given those radical hypotheses, `galoisQZOfClassCharacter_eq_quadQZChar` proves
`galoisQZOfClassCharacter κ = New.quadQZChar a` on the whole absolute Galois
group. This is not evaluation at finitely many primes: it uses Galois
restriction, fixed-subgroup membership, and the unique nontrivial element of
the two-torsion of `New.QZ`.

The lead replay of the complete current source returned 0 in 15553 ms. The
registered build for this module and the fixed-field extractor ended
`Build completed successfully (29587 jobs)`. Every public strict axiom
assertion is exactly `[propext, Classical.choice, Quot.sound]`.

This supplies a reusable algebraic bridge from an ordinary class character to
its explicit Kummer character. It does **not** produce associated-unit support,
principality of a correction half-ideal, retained-prime generation, or zero
localized evaluation kernel. In particular, `a : Kˣ` is not thereby an
`S`-unit, and the full ideal-class part of the even-valuation square-class
sequence still has to be treated; the ordinary `C[2]` lower-bound range and
retained generation remain the actual B5 obstruction.

### Positivity of the ordinary Kummer radical

[proof/K28QuadraticPositivity.lean](../proof/K28QuadraticPositivity.lean) proves
`K28Backward.isTotallyPositive_of_forall_complexConj_eq_zero`: if any unit-valued
quadratic Kummer character kills every complex conjugation, its radicand is
totally positive. The proof extends a real embedding, constructs the prescribed
complex conjugation, and identifies the resulting radicand with a real square.
Consequently `K28Backward.isTotallyPositive_of_classCharacter` applies this to
every radical described by the ordinary class-character Kummer identity, using
the already-proved ordinary real-place vanishing. No positive-radicand,
narrow-class, or ordinary-generation premise is added.

The independent registered build completed successfully with the standard three
axiom assertions for both theorems. This removes a real sign ambiguity in the
Kummer obstruction. It gives neither S-unit membership, finite-place valuation
support, principality of a correction ideal, nor ordinary modulo-square
generation. The finite-place support map and its ideal-class term remain open.

The subsequent
[proof/K28QuadraticSupport.lean](../proof/K28QuadraticSupport.lean) establishes
the finite-place part of the same Kummer obstruction. For an arbitrary closure
place over an odd finite place, inertia invariance of the quadratic Kummer
character implies even logarithmic valuation of its radicand. The proof does
not assume the desired valuation parity: it normalizes the radicand to a square
root of a uniformizer and contradicts transitivity of local tame inertia on
that radical. Consequently `K28Backward.even_valuation_of_classCharacter`
proves that the ordinary class-character radical has even valuation at every
finite place outside the dyadic ideals. Both results have independently
checked standard-three-axiom assertions.

The same inertia argument in fact does not use its stated `h2` hypothesis.
After independently rechecking the complete Galois--Kummer identity, the generic
`even_valuation_of_quadQZChar_inertia_le` now accepts an arbitrary finite place;
`K28Backward.even_valuation_of_classCharacter_all_places` proves even valuation
of an ordinary quadratic character's radical at **every** finite place, dyadic
or not. Direct compilation and the named builds of both `K28QuadraticSupport`
and the actual `K28LocalizedKummerTriviality` consumer succeeded. All three
strict assertions in the strengthened module use only the standard three
axioms. The original odd-place corollary remains for API compatibility.

This does not force an S-unit representative: the correction half-ideal and its
class torsion remain real arithmetic, not a removable denominator or a hidden
generation hypothesis. Positivity and all-place parity do not themselves
construct a principal correction, solve ordinary generation, or prove the final
rank theorem.

### Genuine half-ideal and two-torsion correction

The newly verified
[proof/K28QuadraticIdealCorrection.lean](../proof/K28QuadraticIdealCorrection.lean)
completes the next algebraic step. For an ordinary quadratic class character
and its Kummer radical, including the dyadic places, the theorem
`Elkies28.K28QuadraticIdealCorrection.exists_twoTorsion_correction_of_classCharacter`
constructs an actual invertible fractional ideal `J` with
`(a) = J²` and `(ClassGroup.mk K J)² = 1`. It uses the real
`FractionalIdeal.factorization` equivalence, including its
`Multiplicative (HeightOneSpectrum R →₀ ℤ)` codomain, rather than merely
looking at a principal-ideal relation or a signed exponent vector.

This does **not** assert that `J` is principal. The existing
`K28ClassTwoTorsionBridge.principal_iff_unitTimesFieldSquare_of_spanSingleton_eq_sq`
is the separate bridge to a unit times a field square when that arithmetic
condition is actually supplied. The module was checked both directly and by
the registered `K28QuadraticIdealCorrection:leanArts` build; all three strict
axiom assertions contain only `propext`, `Classical.choice`, and `Quot.sound`.
The remaining ordinary class/unit representatives and generation problem are
unchanged, as is the incomplete certified non-scalar row family.

### Ordinary prime triviality implies local squareness

[proof/K28QuadraticLocalSquare.lean](../proof/K28QuadraticLocalSquare.lean)
proves `K28Backward.isSquare_loc_of_classCharacter_prime_trivial`. At an odd
finite place, triviality of the ordinary quadratic class character at the
prime's class implies squareness of the radical in the corresponding
completion. The proof evaluates the local Artin map on a uniformizer via
inverse Frobenius, removes the inverse using quadraticity, rewrites through the
full ordinary Galois--Kummer identity, and applies the odd-place
Hilbert-symbol criterion together with the valuation-parity theorem.

The lead independently registered the module; its build completed successfully
and the strict axiom assertion uses only `propext`, `Classical.choice`, and
`Quot.sound`. This is a completed forward Kummer/local-splitting bridge, not
an assertion that every finite place is split, nor a reconstruction of the
ordinary class group from a residue matrix. Dyadic places require a separate
local argument; no such argument is inferred from the tame Hilbert equivalence.

The unrestricted version is now proved in
[proof/K28QuadraticSplitting.lean](../proof/K28QuadraticSplitting.lean).
`K28Backward.isSquare_loc_of_classCharacter_prime_trivial_unrestricted` has no
odd-prime or tameness premise. Ordinary unramifiedness kills every local unit;
the ordinary prime condition kills the local Artin value of a uniformizer.
These two facts kill the complete local Artin symbol, yield complete
finite-place splitting, and feed the finite-place Kummer/completion theorem.
Thus the ordinary root is a square in its finite completion, including at
dyadic places.

Its final source was independently replayed with `lake env lean -j1` and then
registered and rebuilt, with a strict standard-three-axiom check. The lead's
fixes make the intended Galois action and the fixed-field unit coercion
explicit; they do not add local-square data or weakening hypotheses. This is
the local characterization to use for the actual small and retained primes,
not a proof of ordinary modulo-square generation or zero evaluation defect.

### Localization of a nonzero evaluation-kernel character to a Kummer root

`proof/K28LocalizedKummerObstruction.lean` proves
`exists_kummer_obstructor_of_mem_ker`. A nonzero character in the true kernel
of `characterEvaluation` yields an ordinary quadratic class character κ on the
original K28 field, a field unit `a`, and a quadratic root α in its genuine
class-quadratic fixed field. The output records κ²=1, κ≠1, α²=a,
K⟮α⟯=⊤, and the complete equality
`galoisQZOfClassCharacter κ = New.quadQZChar a`.

The same output supplies total positivity, even valuations at every odd finite
place, and local squareness at **all genuine smallKPlaces and at every retained
ordinaryPrime j**. The small and retained labels are transported through the
established ordinary class-character dictionary; no numeric prime index alone
is used as an ideal identity. The explicit embedding into `New.Ω` is the
already-proved `(New.Ω.fieldEmb K28Cubic.K).toAlgebra`, rather than a
definitional identification of two different field types.

Direct whole-file replay and registered `leanArts` build both succeed with only
the three standard axioms. Kernel membership remains a real input: this does
not establish δ=0, an S-unit root, ordinary mod-square generation, or the final
rank equality. The next needed step is the ordinary/localized class-character
recovery from this supported root and its exact F2 lifting, currently being
investigated as a separate component.

### Ordinary CFT/Kummer recovery

`proof/K28OrdinaryKummerRecovery.lean` supplies the generic ordinary
class-field counterpart of the positive/supported Kummer construction.
`K28Backward.quadraticLift` canonically sends a multiplicative `ZMod 2` class
character to its `New.QZ`-valued lift, and `quadraticLift_injective` records
injectivity. `galoisQZOfClassCharacter_injective` recovers an arbitrary ordinary
class character from the complete reconstructed Galois character, using
Artin/idele-class surjectivity rather than retained factor-base generation.

For the forward supported root data, the theorem
`K28Backward.galoisQZOfClassCharacter_ordinaryKummerClassCharacter`
proves the **whole-group equality**
`galoisQZOfClassCharacter (ordinaryKummerClassCharacter ...) = New.quadQZChar a`.
It is the whole equality on the Galois group, not a comparison at selected
primes. The class-character theorem and the F2 lift injectivity then recover
the original ordinary class character uniquely from its root. The existing
ordinary-to-S-integer descent is proved compatible with the corresponding
localized character by `descendExtended_quadClassCharacter`.

All eleven declarations were read in full and independently rebuilt by the
lead in the registered `leanArts` target. Source SHA-256 is
`A13CDFF5F5706B0285CDD3622DF7AF6B222568B5A719D6E001F0CE3FD87CAC00`.
Every strict assertion uses only `propext`, `Classical.choice`, and
`Quot.sound`. No ordinaryPiModTwo surjectivity, row relation, class-number,
regulator, retained-generation, or residue matrix premise is added. This makes
the *ordinary* Kummer character description precise without claiming
the remaining full-family or generation facts.

### Full localized functional and retained local-square criterion

`proof/K28LocalizedKummerFunctional.lean` connects the ordinary recovery to
the genuine normalized small class group. Its
`kummerFunctional_modTwoQuot_ordinaryToSmall` theorem evaluates the existing
`K28ActualKummerCharacter.kummerFunctional` after genuine localization and
reduction modulo squares. The factor-class equivalence, S-integer extension and
ordinary class-group generators are transported explicitly.

For a character χ with a compatible ordinary Kummer root, the newer theorem
`kummerFunctional_eq_of_galoisQZOfClassCharacter_eq` recovers the **entire**
localized functional `kummerFunctional ... = χ`, using surjectivity of
`ordinaryToSmall` and the actual quotient maps. This does not use ordinary
factor-base generation or any matrix-row hypothesis.

The coordinate criterion is now exact:
`characterEvaluation_kummerFunctional_eq_zero_iff` proves that a retained
coordinate is zero precisely when the radicand is locally square at that actual
ordinary retained prime. Consequently
`kummerFunctional_mem_ker_characterEvaluation_iff` characterizes kernel
membership by local squareness at all 92638 retained primes. In the other
direction, `exists_kummerFunctional_of_mem_ker` realizes every nonzero current
evaluation-kernel character as such a nonzero supported Kummer functional,
with full positivity, odd-place parity and all genuine small-place local
square conditions.

The final source was independently replayed whole by the lead with
`lake env lean -j1`, returning 0 in 33799.0185 ms. All nine declarations passed
strict standard-three-axiom checks; source SHA-256 is
`55AD092D010CF0074EA0BCC58C6D6BA33457F3F6C0D94054E0B99212EF94586A`.
The next global step is to study triviality of these supported Kummer fields;
the construction itself neither claims them absent nor supplies ordinary
generation or zero evaluation kernel.

### Exact local--global triviality criterion for supported Kummer fields

`proof/K28LocalizedKummerTriviality.lean`, in namespace
`Elkies28.K28LocalizedKummerTriviality`, proves the pointwise/global-square
converse of the previous recovery. In particular,
`kummerFunctional_eq_zero_iff_isSquare` identifies vanishing of the actual
supported localized functional with global squareness of its radicand. The
proof uses the whole ordinary CFT/Kummer recovery, injectivity of the quadratic
lift, and `New.quadQZChar_eq_zero_iff_isSquare`; it does not put squareness of the
radicand or generator generation in as a hypothesis.

The resulting theorem `characterEvaluation_ker_eq_bot_iff_kummer_local_global`
is an exact equivalence. The kernel of `characterEvaluation` is `⊥` if and only
if every field unit `a : K28Cubic.Kˣ` equipped with total positivity, oddness
away from `smallKPlaces`, even valuation logarithms there, and local squareness
at all genuine `smallKPlaces` has the following property: if it is locally a
square at every actual retained `ordinaryPrime j` (`j : Fin 92638`), then it is a
global square. These are the existing supported Kummer conditions; the theorem
does not construct a square witness for unrestricted field elements.

The registered build returned 0; the target itself was built in 16 seconds and
all five exported theorems passed strict assertions using only
`[propext, Classical.choice, Quot.sound]`. Reviewed source SHA-256 is
`5B371ECA6E7DE59963C287E77FF9E900BC2DCAFE693EE174332765BB6AF58932`.

This identifies a precise arithmetic obstruction but does not prove its
right-hand global local-to-global statement. `a : Kˣ` remains a field unit, not
automatically an S-unit; the ideal-class correction and unit/class boundary
remain real. No retained generation, zero defect, complete row family or
unconditional original rank equality is inferred.

## Remaining arithmetic inputs

1. A genuine small-localized upper bound `g(smallPlaces) ≤ 15`. After B0/B1
   this is the only remaining hypothesis of the actual rank endpoint.
2. Prove `certifiedNonScalarLocalizedRowRelations`: for every genuine localized
   character and certified source row below 133640, the reindexed `Amod` row is
   zero. `proof/K28NonScalarOutsideCertificate.lean` supplies exact norm,
   leading-coefficient and bad-fibre cancellation. Commit `ae6bcaf8` instantiates
   them in `proof/K28LocalizedFirstNonScalarRow.lean` to prove the complete first
   non-scalar row. This does not prove the remaining certified family. Raw
   fractional valuations can include negative exponents and non-retained primes;
   deleting a coordinate alone proves neither exactness nor zero.
3. Prove `Function.Surjective (ordinaryPiModTwo ordinaryPrime)`, or otherwise
   establish zero evaluation kernel using genuine localized square generation.
   The transport in `proof/K28OrdinaryRankGeneration.lean` and the five-prime
   connection in `proof/K28LocalizedWeakEndpoint.lean` are already proved. A
   nullity calculation, ordinary two-torsion lower bound, or Minkowski
   factor-base far beyond the retained primes does not supply this generation.

The focused review `research/elkies28-rank/generation/b5-square-torsion-review.md`
rules out using the natural `C[2] → C/2C` map as a free generation theorem:
for the cyclic group of order four it is zero. More generally its image sees
only the elementary cyclic 2-primary summands. Even exhaustion of the 22
explicit square-root classes would still require real retained representatives
and control of higher 2-primary summands. This review supplies no K28
generation or upper-bound theorem.

The desired residual is `g(smallPlaces) ≤ 15`, not a finite-place functional
masquerading as a real sign condition, and not `δ = 0` supplied as an
assumption. See `research/elkies28-rank/generation/B5-generation-arithmetic.md`
for the rigorous separation of the conditional ordinary quotient argument from
the localized generation problem.

## Resource and verification conventions

The earlier finite-pilot branch was `local/k28-localized-mod2`; current A+B
work is on `local/k28-ab-localized-mod2` in the independent worktree.
Parallel route A in `D:\Spaces\Lean\Elkies28` remains read-only. Stable cache
inputs may be copied byte-for-byte but never modified there. Do not concurrently
write the same Lake oleans from two jobs. Installed Lake uses `lake build`
without `-j`; the Lean CLI accepts `lake env lean -j1 file.lean`.

Every numerical certificate needs a literal indexing semantic transport:
`rawData`, `FullData.keep`, and ordinary prime order cannot be replaced by raw
indices, PARI prime order, or input-list order. Current work on raw relations
uses `K28RawPrincipalRelations.rawElement` and certified valuations including
fixed `c1` corrections where relevant.

## A+B switch: bounded ordinary-row import and finite coverage calculations

Work now continues on `local/k28-ab-localized-mod2`. The thirty-one-position
localized collection above is a completed, finite pilot checkpoint, not the
start of another sequence of manual row additions. The new A input is a
selective source import of ordinary integer principal relations from the
third repository at commit
`e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb`.

`proof/NonScalar/OrdinaryPiOn.lean` proves, using the imported declarations,
`Elkies28.NonScalar.ordinaryPiOn_0_20`. Expanding `OrdinaryPiOn`, this says
exactly that every index `i : Fin 149155` with `i.val < 20` satisfies
`ordinaryPi (FullData.A.row i) = 0`. It is a real ordinary integer relation,
not a localized substitute. All 58 source modules in this small dependency
closure were checked against the source Git blobs; no complete aggregate is
included. `research/elkies28-rank/generation/non-scalar-import/pilot-axiom-audit.stdout.log`
records the exact signature and the standard three axioms. The later joint
registered construction of the two ordinary interval modules and
`LocalizedCoverageBound` also returned 0 in 9488.5499 ms.

The intended remaining A input is `OrdinaryPiOn 0 133640`, to be joined with
the separately known scalar-tail relations. The other-machine final aggregate
is pending a new source commit and an independent signature/axiom verification;
this plan does not make the pending aggregate an axiom. The two initial local
large-build attempts hit root-owned resource guards and are not failed
mathematical proofs. The minimal 20-row construction, by contrast, has actually
been built and audited here. Its raw/root source compatibility changes are
restricted to `proof/RawKummer.lean`, `proof/RawLocal.lean`, and
`proof/K28LargeRamifiedFactorCover.lean`.

On the B side, `proof/LocalizedCoverageBound.lean` proves the general finite
linear-algebra consequence of the **actual** coverage inclusion
`ker f ≤ ker detector`:

```text
finrank (ker f) + finrank (range detector) ≤ finrank U,
finrank (ker f) ≤ finrank U - finrank (range detector).
```

All three theorem signatures and standard-three-axiom assertions were checked
directly and in the joint registered build. This does not supply coverage,
world-generation, or that a finite residual list detects an entire supported
class. `research/elkies28-rank/generation/retained-character-verification/`
contains only bounded external data: after correcting the literal triple
multiplication and zero-residue handling, the raw window through 4095 yields
15 independent rows from 2022 eligible candidates. Its read-only replay checks
15 source-linked retained root records and all their nonzero Euler symbols.
This is neither a 22-by-22 inverse nor an ordinary class-rank statement. The
replay now looks up actual retained/keep blocks instead of assuming
raw = retained; special columns are omitted from this generic Datum search,
not asserted to have zero ideal classes.

The independently checked `proof/K28ShortClassCorrectedCover.lean` makes the
remaining class/unit correction precise. If a Kummer half-ideal has
`[J] = [B_c][Q]²`, it proves the class of `J / (B_c Q²)` is trivial. This alone
does not give a unit correction of `a / B_c`: retaining the genuine additional
witness `q : Kˣ` with `toPrincipalIdeal q = Q²` is essential. Under that input,
the theorem `exists_short_dirichlet_formula_of_principal_sq` gives the actual
formula expressing `a` as its 22-term binary short product, a binary product
in the three signed fundamental-system unit directions, and a field square.
The Dirichlet cover uses no claimed explicit fundamental-unit pair, regulator,
or unit index. All eight exported theorems passed the whole-file axiom audit,
using only `[propext, Classical.choice, Quot.sound]`.

Neither a square-cover predicate, this main-principal-square input, a global
short-class cover, ordinary retained square generation, nor kernel `δ = 0`
has been supplied here. The original curve and original integer finrank target
remain unchanged.

### Aggregate consumer and compatibility repair

`proof/K28OrdinaryAggregateBridge.lean` now makes the exact pending A input
visible in the original-curve endpoint. Its three audited theorems prove:

```text
OrdinaryPiOn 0 133640 ->
  ∀ i : Fin 149155, ordinaryPi (FullData.A.row i) = 0
OrdinaryPiOn 0 133640 -> rank elkies28 ≤ 28 + δ
OrdinaryPiOn 0 133640 ->
  Function.Surjective (ordinaryPiModTwo ordinaryPrime) -> rank elkies28 = 28
```

The first implication combines the provided interval with the existing
ordinary scalar-tail theorem `ordinaryPi_A_allScalarRows`. The second uses the
already verified five-real-prime certificate. The third uses the genuine
ordinary-to-localized square-generation bridge. Neither the full interval nor
ordinary modulo-square generation is supplied by this module.

All three standard-three-axiom assertions passed in the direct whole-file
replay. The source SHA256 is
`2E7FB5A05D9B83ADFBD4A842F861CA8FD5996DD89E90ECB2FAB9281C604D3849`.
The actual semantic map is
`Elkies28.K28OrdinarySemanticCompat.ordinaryPiModTwo`; the source uses the
higher recursion-depth setting needed by the scalar-tail interface.

The selective import originally broke the older valuation API: dropping
`RawRootAll` removed `Elkies28.K28CompactRoot.RawRoot` from
`K28ValuationAtoms.lean:13`. The final `proof/RawKummer.lean` retains the older
import and its open namespace, together with the compact-root compatibility
import. It does not change the ordinary presentation, prime map or curve.

The final combined registered build of `K28OrdinaryAggregateBridge`,
`K28ShortClassCorrectedCover`, `K28RootDatumAdapter`,
`LocalizedCoverageBound`, `NonScalar.GeneratedPilotAssembly` and
`NonScalar.OrdinaryPiOn` returned 0 in 464896.3854 ms. Thus the new aggregate
consumer, retained 20-row source closure, short-class correction and old
valuation consumer were checked together after this repair. This does not
promote the pending aggregate completion to a local receipt.

### Retained degree-one residue bridge and a twenty-row detection certificate

`proof/K28RetainedResidueLocalSquare.lean` establishes an explicit ring
equivalence between the actual completion residue field of a datum prime and
`ZMod d.rationalPrime`. For a nonzero residue at an explicitly odd datum
prime, `Datum.isSquare_residue_iff_isSquare_algebraMap` proves that squareness
of the residue is equivalent to squareness in `New.LocField d.primeIdeal`.
The proof uses the true quotient/residue-field transport and existing local
Hensel lemmas. It does not cover zero residues without an extra argument and
does not silently extend to dyadic places.

`proof/K28RetainedResidueCertificate.lean` proves twenty genuine
`ordinaryPrime_at_retainedCoordinate` identities. The selected coordinates are
`18, 19, 29, 40, 47, 52, 57, 94, 153, 156, 188, 225, 419, 1057, 3617, 4476,
5932, 17088, 23984, 64964`. Each one is linked to an explicit root certificate
using the audited keep/raw-tree source block. In the last case the actual raw
coordinate is 65015 while the retained coordinate is 64964; no global
raw=retained or raw-prime injectivity assumption is made.

The same file proves exact GF(2) rank 20 for the selected literal
`residueDetectionMatrix : Matrix (Fin 20) (Fin 22) (ZMod 2)`. A selected
20 by 20 minor has an explicitly asserted two-sided inverse, checked by
`decide+kernel`, and has rank 20. This is a genuine finite-matrix certificate,
not an ordinary class-group rank or a claim that the table is already an
ordinary character evaluation.

All main assertions in both production modules passed registered builds with
only `[propext, Classical.choice, Quot.sound]`. The final certificate source
SHA256 is
`23AA2D557F50554BC93A19D8174DB122575E407EC1842FE2C3F1F292706C2664`.
Detailed scope, source provenance and receipts are in
`research/elkies28-rank/generation/retained-character-verification/README.md`.

The remaining input is substantive: the literal bits must still be connected
to actual short roots at these primes, and supported ordinary quadratic
characters need a genuine root identity, positivity and finite-support data.
The square-root ideal identities by themselves do not prove these conditions.
No ordinary modulo-square generation, zero evaluation kernel, full non-scalar
row completion, or original rank=28 conclusion is asserted by this component.

### First retained local-square row

`proof/K28RetainedResidueSemantics.lean` now connects the first of the selected
primes to the actual short elements. Its `primeIdentity` uses
`K28RootDatumAdapter.toDatum` and the existing root/prime transport to equate
`ordinaryPrime (retainedCoordinate j)` with the chosen real datum prime; no
global raw-index or numeric-label shortcut is introduced.

At `retainedCoordinate 0`, the chosen datum has rational prime 41. The module
proves the ideal has inertia degree 1, supplies the odd-place condition, and
verifies all 22 short-integral-triple residues and quadratic-character values.
The main theorem is

```text
∀ i : Fin 22,
  IsSquare (algebraMap K (New.LocField
    (ordinaryPrime (retainedCoordinate 0))) (shortUnit i : K28Cubic.K)) ↔
  residueDetectionMatrix 0 i = 0
```

The registered `lake build K28RetainedResidueSemantics:leanArts` returned 0 in
30840.6864 ms, for source SHA256
`3D5C93D7D1976EA4016E30F57917106D636475A0B02E76F06E2069B886C58D48`.
The complete signature and all eleven strict standard-three-axiom checks are
visible in the retained local `registered.stdout.log`. No replay `.txt` file
is included in the component commit.

This proves only one of the twenty selected rows. It does not yet construct an
ordinary quadratic character associated to a short unit. Nor does
`shortUnit : Kˣ` automatically supply algebraic-ring unit positivity, support,
principal half-ideal, ordinary generation, or δ=0. The remaining 19 rows and
those class-character inputs remain open alongside the original rank goal.

### Exact positivity classification of the 22 short candidates

`proof/K28ShortUnitPositivity.lean` now proves the sign of each displayed short
field unit at every real embedding of the actual K28 cubic field. The complete
classifier is

```text
New.IsTotallyPositive (shortUnit i : K28Cubic.K) ↔ i ∈ positiveShortIndices
```

where `positiveShortIndices = [0,1,2,3,5,6,7,8,12,13,14,15,17,18]`. The other
eight indices, `[4,9,10,11,16,19,20,21]`, are proved not to be totally positive.
Thus these negative cases are genuine exclusions for the displayed positive
representatives, not just a missing numerical sign certificate. This does not
exclude a different radical representative for an unrelated character.

The proof uses the exact three-real-root classification and frozen integer
brackets already proved in `K28KummerTotalPositivity.lean`, not a floating-point
oracle. It evaluates the actual second integral generator
`(theta^2-k*theta-2*xiD)/c1` and every short-element value, then controls the
quadratic numerator on each interval by an exact Taylor estimate. The literals
are discharged inside Lean. The complete eight exported/sign lemma assertions
use only `propext`, `Classical.choice`, and `Quot.sound`; the direct `-j1` and
registered `K28ShortUnitPositivity:leanArts` builds returned zero before this
component was packaged. The detailed proof and boundary record is at
`research/elkies28-rank/generation/short-unit-real-signs/README.md`.

The previous numerically discovered rank 14 for the positive-column restriction
of the literal residue detection matrix is still external discovery, not a
Lean class-group theorem. Positivity does not supply finite-place support, a
principal correction ideal, all twenty retained local-square rows, or the
ordinary mod-two generation needed by the original rank=28 target.

### Pending-work checkpoint before the revised three-direction plan

The short-unit positivity component is committed at `9b7b277c`, with its
complete real-sign classifier, named build, and strict axiom checks. No running
background job or delegated calculation remains from the transition review.

The non-scalar aggregate source has been merged into upstream main, but that
source presence and the external acceptance report are not an independent
aggregate build in this worktree. The bounded replay and its resource evidence
are recorded in
`research/elkies28-rank/generation/ordinary-nonscalar-acceptance/README.md`.
No interval `[0,100)`, `[0,1000)`, or `[0,133640)` was accepted in that replay.
In particular, the stops were a probe timeout, a missing Batch Olean, and a
Lake invocation that did not forward the intended `-M 8192` and `-j1` options;
they are not mathematical counterexamples to the source relations.

Thus `K28OrdinaryAggregateBridge` still has an actual aggregate input to
consume before its defect-form upper bound becomes unconditional. The A-side
source
`D:/Spaces/Lean/Elkies28/proof/K28AB1Final.lean`
contains an appropriate conditional theorem
`ordinary_range_finrank_eq_twenty_of_raw_relations`; its dependencies and
axioms must be checked here rather than assuming that the whole ordinary
class group is generated or that its class number is 2^20.

The revised plan routes localized work primarily to E3: certified coverage of
the real degree-one prime ideals needed at the proposed cutoff 501264. The
cutoff and proposed analytic generation bound are not yet unconditional
generation statements. The ERH migration, the completed-xi zero
representation, the constant bound, and the actual prime-ideal coverage all
remain separately payable obligations. Full ordinary rows will be consumed at
a dedicated terminal integration point rather than imported by every small
mathematical pilot.

No complete generated NonScalar source tree, Oleans, diagnostic transcripts,
or replay TXT files are included in this checkpoint. Existing local research
files and the three earlier batch-replay JSON modifications are preserved;
this is not a blanket ignore or deletion of unfinished work.
