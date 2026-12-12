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
  genuine localized square-class characters. The *disjunction* of the complete
  rows hypothesis then applies the existing `K28TwoLocal.ker_eq_Nrange`.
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

The scalar tail consists of all 15515 previously certified ordinary rows. An external
GF2 computation using the literal retained rows selected non-scalar source row
prefixes 0..77102 to complement them to rank 92618. This is a reproducible
linear-algebra selection, **not yet a Lean theorem or a real-semantics
certificate**. No proof below assumes that external rank as an arithmetic fact.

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

## Remaining arithmetic inputs

1. A genuine small-localized upper bound `g(smallPlaces) ≤ 15`. After B0/B1
   this is the only remaining hypothesis of the actual rank endpoint.
2. Prove the actually used full rows are zero in the true ordinary class group.
   Raw fractional valuations can include negative exponents and contributions
   from the non-retained primes. A deleted matrix coordinate alone proves
   neither exactness nor zero.
3. Prove the genuine **localized square classes** are generated by retained
   primes (or otherwise bound the evaluation defect by zero). A nullity
   calculation, an ordinary two-torsion lower bound, or a Minkowski
   factor-base far beyond the retained primes does not supply this generation.

The desired residual is `g(smallPlaces) ≤ 15`, not a finite-place functional
masquerading as a real sign condition, and not `δ = 0` supplied as an
assumption. See `research/elkies28-rank/generation/B5-generation-arithmetic.md`
for the rigorous separation of the conditional ordinary quotient argument from
the localized generation problem.

## Resource and verification conventions

This branch is `local/k28-localized-mod2` in the independent worktree.
Parallel route A in `D:\Spaces\Lean\Elkies28` remains read-only. Stable cache
inputs may be copied byte-for-byte but never modified there. Do not concurrently
write the same Lake oleans from two jobs. Installed Lake uses `lake build`
without `-j`; the Lean CLI accepts `lake env lean -j1 file.lean`.

Every numerical certificate needs a literal indexing semantic transport:
`rawData`, `FullData.keep`, and ordinary prime order cannot be replaced by raw
indices, PARI prime order, or input-list order. Current work on raw relations
uses `K28RawPrincipalRelations.rawElement` and certified valuations including
fixed `c1` corrections where relevant.
