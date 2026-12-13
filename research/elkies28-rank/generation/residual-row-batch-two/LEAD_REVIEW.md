# Lead review: residual batch two

The lead independently replayed `proof/K28ResidualRowBatchTwo.lean`, rather than relying on the producer's earlier successful build.

## Actual results

- Source SHA-256: `877f1607ce9ee00171457c9308605faf1265753a2dc41537c0190bbe6b169c23`.
- `generate.py --check` independently reconstructed identical production source bytes; its result is in `lead-input-replay.stdout.log`.
- Whole-file `lake env lean -j1` lead replay returned 0 in **318915 ms**; see `lead-replay-result.txt` and `lead-replay.stdout.log`.
- Registered `lake build K28ResidualRowBatchTwo:leanArts K28PilotFifteenRows:leanArts`, together with the separately checked fifteen-position wrapper, returned 0 in **354007 ms**. See `../pilot-fifteen-rows/registered-build-result.txt` and its scoped signature/axiom output.

All twelve assertions passed `assert_axioms_only`. Direct and transported localized relations use only `[propext, Classical.choice, Quot.sound]`; the literal index bridges use only `[propext, Quot.sound]`.

## Scope and semantic checks

The actual source rows / residual slots / certified positions are:

- 38399 / 23 / 83441: 21 CSR entries, 13 selected roots, positive algebraic norm;
- 39369 / 24 / 83442: 20 CSR entries, 12 selected roots, positive norm;
- 73163 / 25 / 83443: 20 CSR entries, 11 selected roots, positive norm;
- 110028 / 26 / 83444: 22 CSR entries, 13 selected roots, positive norm.

Each proof supplies actual `rawData.get` datum identification, `primeOfCert_certOfDatum`, norm/ideal absolute norm, selected raw valuations, exact signed CSR decoding, nondivisibility and root congruence, and the full norm-prime-cover. Selected rational primes are proved pairwise distinct for that row alone. Coefficients are gathered by actual prime with `finiteExponents` before reducing modulo two. The remaining nonzero CSR coordinates have genuine SmallNine below-prime certificates.

No retained-coordinate enumeration, global raw-prime injectivity, ordinary integral-row relation, generation or surjectivity assumption, GRH, new axiom, `native_decide`, or original-rank conclusion is used. This adds four actual localized relations and their certified-index transports, not a proof for any other certified row. The longer registry output is intentionally untracked; compact independently generated receipts and the scoped replay logs are retained instead.
