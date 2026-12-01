# Actual local unit and semantic components

## Status

This directory collects the accepted K/F/I/L components from
`smx4zbdnr/m11,m12,m4,m2`. These are **not** a proof of
`ERHLiteratureInputs.DKSWDyadicUnits`, normalized annihilation, ERH, or the
Elkies rank equality.

The main exact statement is
`DKSW.Endpoint.exists_standard_unit_of_h10_word` in
`EndpointFromPrincipalCorrection.lean`. Its premises remain explicit:
a genuine fractional-ideal equation (10), an honest refined divisor equality
against `DKSW.ThetaDivisor.orbitWordDivisor`, and the scaled raw character sum.
Only after those are supplied does it produce a unit with the four local
conclusions on the actual layer, including the final $2^{n-2}$ power.

## Component map

* `BaseCaseVacuity.lean`, `LayerNonVacuity.lean`,
  `SmoothingNonVacuity.lean`, `SplitPremiseNonVacuity.lean`: eleven new
  semantic declarations, independently replayed in
  `SemanticAudit.replay.log`. `SemanticUpstreamAudit.lean` directly imports
  global Chebotarev and rechecks three upstream inputs. The rank-one case is
  excluded only for the literal endpoint's `HasUnitSubStar` premise.
* `UnitFromPrincipalCorrection.lean`, `UnitDivisorSupport.lean`,
  `UnitFromMinusAnnihilation.lean`: sixteen checked declarations construct
  the actual $z/cz$ unit from the ideal-level correction and derive its
  valuations, support, complex norms and smoothing congruences. Their local
  compiler receipts are preserved here; a complete independent replay of
  every accepted upstream dependency is **not** claimed by this directory.
  See the R17/R18 independent replays for those upstream sources.
* `FinalPowering.lean`: the generic power preservation theorem from m2.
  `RefinedUnitPower.lean`: m4's explicit inverse-orbit conventions.
  These overlap; they are not two independent arithmetic inputs.
* `EndpointFromPrincipalCorrection.lean`: composes the actual ideal unit,
  free-orbit coefficient calculation and power. `EndpointInspect.log`
  records the explicit q binding and the clean imported axiom report.
* `UnitFromCorrectionResult.md`, `SemanticAudit.md`,
  `RefinedEndpointResult.md`: source and scope reports. `GAP_LEDGER.md`
  synthesizes the remaining dependency arrows and now carries an integration
  update; its historical cache statements are not current claims.

The semantic replay and Jacobi replay are complete for their named source
sets. The three local unit modules have actual successful compiler and
axiom receipts but were not all replayed afresh during this integration; this
is retained as a verification limitation, not rewritten as a clean-room audit.

## Missing inputs

The normalized global $\delta$ and its true annihilation, the full-dual
away-from-two relation, the selected normalized divisor equation, and the
finite-group-to-literal-quotient analytic assembly are still missing. No h9,
hfit, desired unit, or prenormalized analytic equality has been silently added
as an axiom. The general $n=1,F=\mathbb Q$ theorem is not proved by the
semantic exclusion in the specialized endpoint.
