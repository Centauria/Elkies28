# K28 ordinary semantic compatibility layer (direction H)

## Result

`K28OrdinarySemanticCompat.lean` compiles in one common environment with:

- the accepted complete family `K28OrdinaryPresentation.ordinaryPrime`, its
  `ordinaryClass` and `ordinaryPi`;
- universal and raw principal relations;
- the literal `FullData.A` matrix and its accepted mod-two rank lower bound;
- `ClassRankMatrix`'s direct mod-two quotient machinery; and
- the literal integral-kernel/class-cardinality criterion.

The general bridge proofs are re-elaborated in the new namespace
`Elkies28.K28OrdinarySemanticCompat`, using the accepted
`K28OrdinaryRankBridge` source as a dependency. This module does **not** import
`K28OrdinaryRankBridge.olean` or `TauCeti.RingTheory.ClassGroup.Basic`. Thus it
does not pretend to relate constants from two environments that cannot be
jointly imported. Its produced-family equalities are proved against these
fresh, source-identical compatibility definitions and the actual producer.

## Actual declaration interface

In particular, the module proves:

- `produced_ordinaryPrime_eq_rawPrime_keep`: exact retained/raw index
  semantics, `ordinaryPrime j = rawPrime (FullData.keep j)`;
- `produced_ordinaryPi_eq_finitePi`: the actual producer is exactly the
  principal-relation finite map on the actual prime family;
- `produced_surjective_ordinaryPiModTwo_iff_twoSpan`: surjectivity of the
  actual direct mod-two map is equivalent to the requested two-span statement;
- `produced_ordinaryPiModTwo_fullData_row_of_mem_integral_ker` and
  `produced_finrank_range_le_twenty_of_raw_relations`: actual-family versions
  of the one-way integral-to-mod-two semantics and rank consequence;
- `produced_universalPi_finiteExponents`: universal evaluation on a finite
  exponent vector computes the actual ordinary map;
- `produced_raw_row_mem_ker` and
  `produced_raw_row_mem_ker_of_factorization`: exact raw (not scaledRaw)
  principal exponent/factorization certificates give a row in the kernel of
  the actual produced `ordinaryPi`;
- `produced_ordinaryPi_eq_zero_of_principalExponents_eq` and
  `produced_ordinaryPi_eq_zero_of_factorization`: the corresponding general
  field-unit entry points; and
- `produced_literal_kernel_criterion`: with actual all-row relations and
  integral surjectivity, literal integral exactness is equivalent to equality
  of the presented and true class cardinalities.

The row-relation and generation/surjection statements are premises only where
they are mathematically required. No `hrows`, `hgen`, class number, saturation,
generation, or integral exactness theorem is asserted for K28 here.

## Collision diagnostic

`ImportCollisionProbe.lean` intentionally imports the old two stacks and fails
with the exact error:

```text
import TauCeti.RingTheory.FractionalIdeal.Operations failed, environment already contains 'FractionalIdeal.toPrincipalIdeal_eq_one_iff' from LowerBoundLocal
```

This expected failure is recorded separately. The successful compatibility
module avoids that import pair rather than renaming either protected source or
shadowing its module.

## Verification and adopted artifacts

`replay.sh` checks `SOURCE.sha256` and all 23 entries of
`DEPENDENCIES.sha256`, requires the pinned Lean 4.36.0 toolchain and exactly 14
base `LEAN_PATH` entries, rejects `/opt` fallbacks, uses `-j1` and an external
`flock` on descriptor 9, and freshly elaborates the final source. It then
requires exactly 25 `#print axioms` reports, all contained in
`{propext, Classical.choice, Quot.sound}`.

The fresh replay record is `verification/replay2/`: raw Lean logs, expanded
signatures, raw axiom output, dependency/source checks, real UTC status,
`axioms.json`, and the rebuilt private `.olean`. The adopted ordinary-family,
principal-relation, raw-matrix, BDF/class-rank, and literal-criterion caches
were dependencies only; they were not rebuilt by this component. The earlier
narrower `verification/replay1/` record is retained unchanged.
