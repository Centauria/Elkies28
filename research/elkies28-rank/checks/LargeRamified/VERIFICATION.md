# Large ramified/localization certificate package

**Scope:** exact real normalized-factor cover, localized multiplicative and mod-two relations; not `dim W = 2`, `g_S₀=15`, BDF generation, or `rank_elkies28`.

Actual contents: three maximal-order ramified decompositions (20650099, P1, P2) and their two-element fibres, six normalized-factor prime instances, an exact complementary-prime `smallPlaces` normalization, full `hcover` and `2r+u=0` relations, and `ker_small_to_full_modTwo`, whose kernel is precisely the span of the three ramified classes. The `CoreExact` files use accepted core `SInteger` localization to avoid an old TauCeti name collision; they do not add generation, presentation, or maximality premises.

`BigPrimeKummer.lean` has two proof-body API migrations (`multiplicity_eq_count_normalizedFactors` removes the old `hmap_ne_zero` argument). No declaration changes, especially no change in semantic objects. The historical earlier hash-copy discrepancy is retained only as a provenance correction, not as evidence of source equality.

`replay.sh` compiles all 11 source modules from this directory with the pinned Lean 4.36 and exact 14-entry path. It uses the accepted 67-stage `FactorRingTransport` and local APIs as explicitly cached dependencies. It does not reuse the package's own inputs as compiled outputs or replay the raw-matrix/67 closures.

`verification/K28LargeRamifiedAudit.log` has the five expanded signatures and eight standard-only axiom reports. `Receipt.sha256` covers fixed inputs and completed replay outputs, excluding a live terminal stream. Remaining goals are $g_{S_0}=15$ and $\dim W=2$, then the ordinary/BDF inputs and the final `hg≤13`.
