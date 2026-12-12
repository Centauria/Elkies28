# Accepted B2 evidence (agent-5)

2026-12-13 (local timestamps in filenames/job logs).

**Actual RC0 build:** `lake env lean proof/K28LocalizedMod2Bound.lean -j1 -o .lake/build/lib/lean/K28LocalizedMod2Bound.olean` returned `RC=0` from job `pwsh-df38e234d3eb493d`. Console log: `bound-refreshed.log`. Main file has no `sorry` or `admit`; its two exported dimension theorems report only `[propext, Classical.choice, Quot.sound]`.

**Independent axioms gate:** `lake env lean proof/K28LocalizedMod2BoundAudit.lean -j1` returned `AUDIT_RC=0` (job `pwsh-a05a8ff771fa4303`), log `audit-success.log`. Seven actual theorem checks passed, including per-row range inclusion, genuine small prime certificate, actual-small-place 15+delta, generic 15+delta and hgen-conditioned 15.

**Sequentially rebuilt real interfaces:** `characters-refresh.log` reports evaluation and the per-row zero-map relation standard three axioms. `transport-refresh.log` actual `TRANSPORT_RC=0` from job `pwsh-4e5accc71d104f9a`. Its real-prime transport requires an exact normalized-factor smallPlace membership, not a guessed numerical index. Earlier stale local-instance errors were removed by these genuine rebuilds, not by a new axiom or special mathematical assumption.

**Generic rank core:** `proof/LocalizedEvaluationBoundCore.lean` imported as lead's verified module, using `(f,N,C)` and `range f ≤ range N`, injective N, `hC` on any provided representative. Bound also performs real dual/rank-nullity arithmetic. Small restriction is `Nmod.submatrix col id`, exactly the orientation required by agent 7. The local finite-dual instance follows from true finite S-localized ClassGroup, via `Module.finite_of_finite (ZMod 2)`.

## Must not overclaim

1. `hrows : ∀ i : Fin 149155, ordinaryPi (FullData.A.row i) = 0` remains an explicit **all-row** hypothesis. No such full row proof is supplied here. Each individual `row_mulVec_characterEvaluation_of_ordinaryPi` and `Amod_mulVec_characterEvaluation_coordinate_of_row` is available for incremental filling.
2. δ = finrank(ker characterEvaluation) is retained. Injectivity / δ=0 is only deduced from explicit hgen, not automatic. `ordinaryPi` surjectivity or a complete integral presentation kernel is never assumed.
3. Rank >=5 of C (or its genuine small-prime column restriction) remains a separate supplied theorem/certificate. Original B2 does not derive it from the large 149155×92638 relation matrix.
4. Agent 7's fifth full file is **not claimed accepted here**. His source `research/elkies28-rank/checks/LocalizedSmallRestriction/K28SmallFiveCertificate.lean` presents `[0,5,11,14,4899]` and `[0,1,3,4,8]`, with `fiveRestriction_eq_smallPrimeColumnRestriction` definitional `rfl`; his partial output `../LocalizedSmallRestriction/minor-production.stdout.log` records literal five-row identity, det=1 and rank>=5 standard three axioms. This partial check is not a substitute for his integrated file's RC0, which Agent 7 must report. No move into proof/ or lakefile integration by agent-5. Agent 3's earlier API is not needed by B2. He advised `Nmod.submatrix col id`, followed here rather than a transposed proposal.
5. Files are currently untracked in git and await lead enumeration of `K28LocalizedMod2Characters` and `K28LocalizedMod2Bound`; no lakefile was altered.

`bound-final.log` and similar prior files document failed earlier attempts. They must not be substituted for the accepted ones above. `bound-before-pure-core-integration.lean` is a pre-core snapshot, not current production.
