# Lead replay of residual relation data (external level only)

This directory contains bounded **discovery/data** outputs, not new Lean
arithmetic proofs.  Lead launched the two producers directly using the bundled
Python runtime and inspected the accepted records, not merely agent status
messages.  The relevant sources are `worker-a/pilot.py`, `worker-b/pilot.py`,
`worker-a/pilot.json`, `worker-b/discovery.json` and their respective README.
There are still 84,000 and 76,446 live non-scalar row obligations on the two
sides of the existing selected row family; this is only a finite pilot.

## Independent execution results

`worker-a/lead-replay-result.txt`: `WORKER_A_INDEPENDENT_REPLAY_RC=0`.
This inspected source-only non-scalar ordinals 0..63, materialized 16 rows,
and accepted all 16 with exact complete norm support/cofactor one in this
classification.  There are no discarded nonzero raw coordinates.  The actual
non-scalar row-order map explains why source indices differ from residual slot
indices; a scalar row must be skipped rather than re-labelled as a relation.

`worker-b/lead-replay-result.txt`: `RESIDUAL_DATA_REPLAY_RC=0`.
It covered ALL literal residual slots 17..32 in the requested prefix, not just
the four source-only rows before some repeatedly sorting or taking head.  At
literal slots 17 and 32 the source is in the scalar tail: source rows 144030
and 148020.  It skipped them for the existing scalar-tail theorem.  The other
14 all have complete exact norm/root/CSR/keep/Datum classifications, with four
negative signed algebraic norms handled explicitly.  They correspond to
positions 83436..83449, sources
109300,100165,67279,62450,86721,38399,39369,73163,110028,84352,105124,99399,32615,70298.

For both producers the returned records check nonzero decoded raw CSR entries,
raw-column labels, Datum raw root, translated root, rational prime and norm
valuation, actual keep/inverse data, congruence mod p and equality of the
remaining cofactor to one.  Selected rational primes are pairwise-distinct.
There are special NonScalar/keep certificate obligations which a Lean proof
still must discharge with the existing `K28LocalizedFiniteSparseSupport`
semantic theorem.  These data neither assert ordinary integral row=0 nor
ordinary modulo-two factor-base generation.  A residue label is not sufficient
by itself for that Lean proof.

## Literal source-index caution

The only independently decoded source array printed by the initial source-index
probe is in `research/elkies28-rank/generation/residual-row-probe/probe.stdout.log`:

```text
[34672,31408,139758,89675,18180,102499,130544,84277,39347,77133,112058,54560,
54935,122736,138828,22950,11394,144030,109300,100165,67279,62450,86721,38399,
39369,73163,110028,84352,105124,99399,32615,70298]
```

The adjacent printed list `[0,1,3,4]` was only a four-element prefix of a filter
of source-only non-scalar positions; it was not the entire filter.  Worker-a's
later explicitly decoded selected-k map includes k1→literal slot1/source31408,
k2→slot3/source89675, and k15→slot18/source109300.  One row can appear in two
chosen data categories because the producers have different definition-based
selection rules; there is no independence claim for these raw source rows.

## Next verification step

A candidate becomes an actual row relation only after its generated complete
Lean file directly elaborates, has the expected `Amod.mulVec
(characterEvaluation χ) source=0` type, and passes `assert_axioms_only`.  Lead
must replay any agent-produced proof independently before integrating it.  The
four-source-row wrapper includes residual 83418/source34672 after that separate
verification; it is not the full family and no ordinary mod-square generation
theorem has been inferred from these external data.
