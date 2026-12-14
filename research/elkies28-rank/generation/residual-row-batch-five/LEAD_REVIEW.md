# Lead review: residual batch five

## Source and actual verification

- `proof/K28ResidualRowBatchFive.lean`, 1475 lines, source SHA256
  `94989621DF4CE15B43781E87BA9A28A023E524BAE799819AA1A45FD9E41FD4F6`.
- The lead read the complete production source, including selected rawDatum providers, literal CSR decode, signed norm and positive ideal absolute-norm certificates, complete norm-prime partitions, SmallNine support outside the selected family, and genuine maximal-order prime identities.
- The lead's whole-file `-j1` replay returned `RESIDUAL_BATCH_FIVE_LEAD_RC=0` in 249585.523 ms. Twelve explicit `assert_axioms_only` checks passed; direct and transported relations use only `propext`, `Classical.choice`, `Quot.sound`. Literal row bridges additionally contain no `Classical.choice`.
- The workspace Python `generate.py --check` independently rebuilt the same 1475 lines and the validated bounded discovery data without changing the source.
- The named `lake build K28ResidualRowBatchFive:leanArts K28PilotTwentySevenRows:leanArts` returned zero in 275879.3419 ms, including the same twelve declarations and the three new twenty-seven-position consumers.

## Actual arithmetic

| source row | certified position | nonzero CSR entries | selected raw roots | SmallNine entries | norm sign |
| --- | --- | --- | --- | --- | --- |
| 125816 | 83455 | 21 | 11 | 10 | -1 |
| 31132 | 83456 | 20 | 12 | 8 | +1 |
| 94637 | 83457 | 23 | 14 | 9 | -1 |
| 111209 | 83458 | 21 | 11 | 10 | -1 |

Each raw root is linked to a real `ofDatum` entry in `rawData` and hence to the actual maximal-order ideal `primeOfCert`, not merely matched by prime or root labels. The bounded local root uniqueness checks depend on the actual non-divisibility and modular-root hypotheses. Unselected nonzero CSR positions are not assumed to have zero class: their raw primes are certified to be transported into one of the rational SmallNine places and vanish only after the real small localization.

Selected actual prime coefficients are aggregated as integers before casting to `ZMod 2`. The per-row finite selected-prime injectivity is derived from distinct rational-point norms. No global rawPrime injectivity or raw/retained-label coincidence is used.

## Unresolved obligations

These are four additional genuine localized non-scalar relations, not `ordinaryPi` integer relations and not the whole certified row family. They do not prove ordinary modulo-square generation, ker `characterEvaluation` = bottom, a class-number theorem, GRH, or the original Elkies rank equality.
