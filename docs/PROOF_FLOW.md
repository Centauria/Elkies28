# Proof dependency flow

**Status: the unconditional rank-28 theorem is proved.** The final statement
is the global root declaration

```lean
theorem rank_elkies28 :
    Module.finrank ℤ
      EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28
```

in [`proof/K28RouteEUnconditionalRank.lean`](../proof/K28RouteEUnconditionalRank.lean).
The machine-readable diagram source is [PROOF_FLOW.mmd](PROOF_FLOW.mmd); this
page embeds the same flow.

```mermaid
flowchart TB
  subgraph GEN["Generated ordinary source (proof/NonScalar, authoritative from origin/main)"]
    TREE["1,337 Batches → 1,337 BatchIntervals → 93 Blocks → 149 Aggregates"]:::done
    INT["ordinaryPiOn_0_133640"]:::done
    TREE --> INT
  end

  subgraph ORD["Ordinary row relations and mod-two range"]
    SCALAR["scalar tail: ordinaryPi_A_allScalarRows<br/>133640 ≤ i < 149155"]:::done
    ROWS["ordinaryRows_all : all 149155 rows"]:::done
    RANGE["ordinaryRange_finrank_eq_twenty :<br/>range dimension of ordinaryPiModTwo = 20"]:::done
    INT --> ROWS
    SCALAR --> ROWS
    INT --> RANGE
  end

  subgraph RE["Route E generation"]
    OAI["OAI.NumberTheory.ExtendedRiemannHypothesis.<br/>dedekindZeta_criticalLine<br/>(a Lean-proved theorem, not an axiom)"]:::done
    E2["RouteE.ERHCompletedBridge<br/>RouteE.FinalGeneration"]:::done
    COV["RouteE coverage / retained primes"]:::done
    HGEN["hgen_routeE_unconditional :<br/>Surjective ordinaryPiModTwo"]:::done
    OAI --> E2
    E2 --> HGEN
    COV --> HGEN
  end

  subgraph RANK["Rank assembly for the original curve"]
    KER["K28OrdinaryRankGeneration:<br/>all rows + mod-two surjectivity<br/>→ localized kernel and rank endpoint"]:::done
    UPPER["rank ≤ 28"]:::done
    LOWER["OMA.solution : 28 ≤ rank"]:::done
    EQ["rank_elkies28 :<br/>Module.finrank ℤ elkies28.Point = 28"]:::done
    ROWS --> KER
    HGEN --> KER
    KER --> UPPER
    UPPER --> EQ
    LOWER --> EQ
  end

  AUDIT["K28Audit.Rank28 :<br/>#check, #print sig, #print axioms,<br/>assert_axioms_only"]:::engineering
  EQ --> AUDIT
  RANGE -. independent audited conclusion .-> AUDIT
  HGEN --> AUDIT

  classDef done fill:#e6f4ea,stroke:#2e7d32,color:#1b5e20
  classDef engineering fill:#eceff1,stroke:#546e7a,color:#263238
```

## Reading the diagram

- Green nodes are proved Lean declarations; gray denotes the audit layer, not a
  mathematical assumption.
- The generated tree is the authoritative `origin/main` source. It supplies
  the complete non-scalar interval through the final aggregate
  `NonScalar.GeneratedAggregates.R000000R133640`.
- The scalar tail comes from the existing main development. Together with the
  non-scalar interval it gives `ordinaryRows_all`, all 149,155 ordinary rows.
- The independent `ordinaryRange_finrank_eq_twenty` result records that the
  actual ordinary mod-two image has dimension 20. It is audited separately and
  is not a claim about the full class number.
- Route E derives `hgen_routeE_unconditional` using the ported OpenAI ERH
  theorem and the retained-prime coverage development. The ERH statement is a
  proved Lean theorem, not a hypothesis in the final theorem.
- The rank-generation endpoint combines the all-rows result with mod-two
  surjectivity, and the original lower bound `OMA.solution` supplies the other
  inequality. The final declaration is the unconditional equality.

The older `dim W = 2` result and the old `K28Audit.All` remain in the tree as
historical supporting components. They are not nodes in the final rank
closure. The complete ordinary class-number problem (exact presentation,
class number, odd-primary index, and E's stronger integer-generation result)
is outside the scope of this release.
