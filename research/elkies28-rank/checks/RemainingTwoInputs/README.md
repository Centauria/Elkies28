# Direct fibre consumers and full-boundary audit

**Status: independently rebuilt scoped adapter/audit.  This does not prove 26
places, exhaustion at any individual bad prime, localized rank, GRH, or OMA.solution.**

`formal/RemainingTwoInputs.lean` provides two direct consumers for the now
assembled actual norm/factor chain:

* `rank_elkies28_eq_28_of_primesOver_sum_and_localized_class` accepts
  `∑_v Nat.card (v.asIdeal.primesOver ...)=26`, plus
  `classTorsionRank2 (T.integer ...)≤12`;
* its `under`-fibre analog accepts the corresponding literal under-fibre sum,
  again with the true localized rank bound.  These are exactly the formats for
  explicit ideal splitting and exhaustion certificates.

It also checks `e28LocalizedClassRank := rfl` is that local ring, not plain
factorIntegralClosure or ordinary K28B.  The ordinary unit rank and him have
been discharged by previous ring-equivalence and base-cardinality/scalar-norm
components, rather than re-entering as silent arithmetic assumptions.

The member serially rebuilt 14 selected boundary modules in about 44.9 s: the
Pratt and actual bad-place component, norm-factor and scalar chains,
unit-rank/dimension, prime fibres, ring transport and all closing adapters.
Final consumption compiled from those fresh objects in 3.14 s in my independent
rebuild.  All `selected-source.sha256`, `deliverable.sha256` and source/log
hash verification pass.  The audit normalizes and independently recounts 87
axiom sets: every one is a subset of
`{propext, Classical.choice, Quot.sound}`.  It does not claim buildup of every
other transitive local module (43 in the import list), so that limit is precise.

This is a certificate-consumer and type-boundary checkpoint, not proof of a
fiber count.  First open: the literal base-p place above 2 needs a two-element
`primesOver` type, including distinctness/exhaustion.  Last in the list: P2
similarly.  The other ten fibre counts and the genuine localized HG remain
independently open.  No `g=20` is produced using only hgen/hA/hk; the relevant
Brumer–Kramer/elliptic input remains a separately identified condition.

`REPORT.md`, `logs/`, `audit/`, `rebuild_selected.sh`, and the independent
`IndependentRebuild.log/.time` are all preserved here.  Ledger accepts only
this scoped boundary/consumer, not the original numeric goal.
