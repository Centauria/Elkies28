# Independent actual norm/factor audit and finite-certificate consumers

## Outcome and scope

The merged `hU`/`him`/factor-ring bridge is internally aligned.  It has no
hidden ordinary-class-group substitution and no third numerical input.  This
is a scoped result, **not** an unconditional
`Module.finrank ℤ elkies28.Point = 28`, not a new `OMA.solution`, and not a proof
of `T.ncard = 26` or a localized class-rank bound.

`RemainingTwoInputs.lean` proves two original-goal consumers:

* `rank_elkies28_eq_28_of_primesOver_sum_and_localized_class` takes the sum of
  `Nat.card (v.asIdeal.primesOver B)` over the literal bad-prime subtype equal
  to 26, and `classTorsionRank2 (T.integer FactorField) ≤ 12`.
* `rank_elkies28_eq_28_of_under_fibre_sum_and_localized_class` takes the
  equivalent sum over literal `under` fibres and the same localized class bound.

Thus a prime-by-prime ideal decomposition/exhaustion certificate can be consumed
directly.  The consumers discharge the ordinary unit-rank input using the real
factor-ring equivalence and discharge `him ≥ 13` using the proved literal base
count and scalar-norm injection.  `e28LocalizedClassRank_def` checks by `rfl`
that the abbreviated class invariant is on the actual S-integer ring, not on the
ordinary factor integers.  The already existing equivalence
`T.ncard = 26 ↔ dimE28UnitSquare = 29` was also axiom-checked; it does not invoke
any class-rank premise.

## Independent source rebuild

The command `./rebuild_selected.sh` serially rebuilt the following 14 current
source modules with Lean 4.33.1, `lean -j 1`, writing only this member's `build/`
and `logs/` directories:

```
PrattCertificates BadPrimePlaces FactorNormDimension ScalarNormImage
NormUnitLocalized ScalarNormConsumer HimClosed UnitSquareRank
UnitRankTransport PrimeAboveFibres FactorRingTransport
NormUnitClosingAdapter UnitSpaceBridge NormUnitFullAdapter
```

Every exit code is zero; the total measured wall time was about 44.9 seconds,
with max RSS around 6.85 GB per process.  The final consumer was then rebuilt
against these fresh oleans in 3.42 seconds (max RSS 6,826,856 KiB), exit zero.
Commands are in `rebuild_selected.sh` and `audit/final-consumer-command.txt`.
Source hashes are in `audit/selected-source.sha256` and
`audit/consumer-source.sha256`; output hashes are in `audit/deliverable.sha256`.
The full status table is `logs/selected-build-status.tsv`.

This is a fresh rebuild of the selected 14-module merged boundary, not a claim
to have rebuilt all 43 local source files in the import closure.  Other local
imports come from `.scratch/descent-export`.  The kernel's transitive
`#print axioms` checks cover the declarations actually used by the final
consumer.  `audit/rebuild-summary.txt` records 87 axiom reports and zero
`error:`/`sorryAx`/nonstandard-axiom findings; all are subsets of
`propext`, `Classical.choice`, and `Quot.sound`.

## Exact open boundary

No ideal-prime decomposition or exhaustion theorem at any individual bad prime
was proved here.  The **first** unclosed finite place certificate is at the
literal base place above `2`: prove its `primesOver B` subtype has exactly two
elements, including distinctness and exhaustion.  The **last** such certificate
in the current 12-prime enumeration is at `P2`, also with expected cardinality
two.  Together with the ten intermediate fibre counts, these must yield the
literal sum 26.  GP's maximal-model `split3.stdout` is not asserted as a Lean
proof of any of these claims.

Independently, the final remaining class input is the genuine
`classTorsionRank2 (T.integer FactorField) ≤ 12`; no full localized presentation
matrix or required rank was supplied.  The d4 observation that certain stronger
conditional data could force `g_S ≥ 13` is not used as a theorem here.  In
particular, `g = 20` from `K28SelmerAdapter` requires the additional `bk`
hypothesis, not merely `hgen`, `hA`, and matrix rank.  Any such no-go must retain
those hypotheses and does not refute the rank-28 assertion itself.
