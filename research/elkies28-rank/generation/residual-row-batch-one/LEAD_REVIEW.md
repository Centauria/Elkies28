# Independent lead review: residual batch one

## Accepted scope

Exactly four localized relations are verified: source 100165 at certified
position 83437; 67279 at 83438; 62450 at 83439; and 86721 at 83440.
Their literal residual table slots are respectively 19, 20, 21 and 22.
This is not a family theorem, an ordinary generation theorem, or an original
rank theorem.

The reviewed production source is `proof/K28ResidualRowBatchOne.lean`, 1467
lines with SHA-256
`9f69b79d7d6f01a9e939dd5ff657b4c365b43bc1d69ac9514c094495ef996232`.
The gaps left from the producer's data are actually discharged by Lean:
each rawData literal lookup identifies a genuine root Datum and its prime;
signed algebraic norms and ideal absolute norms use the genuine cubic
`norm_sub_mul_theta`; complete products, selected valuations, root
congruences and exceptional small-prime exclusions are proved from the field
definitions. Every row has 21 nonzero entries, with 12, 12, 11 and 12 selected
roots respectively and 9, 9, 10 and 9 real SmallNine coordinates. The 100165
algebraic norm is negative; the other three algebraic norms are positive.

## Semantics of prime aggregation

The proofs use `finiteExponents` with actual `primeOfCert` values, not a
retained-coordinate enumeration or global prime-index injectivity assumption.
Each selected family has its own genuine rational-prime identification and
locally proved injectivity, so the aggregate parity equation is justified.
All non-selected nonzero raw entries have explicit genuine rational-prime
below identifications. No deleted raw coordinate is silently assigned zero,
and no ordinary integral-row relation or ordinary mod-square surjectivity is
claimed. This is exactly the intended consumption of
`K28UniformCSRPrincipalRelations`.

## Lead-verified receipts

1. Whole-file `lake env lean -j1` replay with explicit OLean/ILean:
   `RESIDUAL_BATCH_ONE_LEAD_RC=0`, elapsed **282410 ms**, source unchanged,
   explicit OLean present. All 12 `assert_axioms_only` checks passed. The 8
   direct/transported relations use `[propext, Classical.choice, Quot.sound]`;
   the four literal index proofs use `[propext, Quot.sound]`.
   See `lead-replay-result.txt` and `lead-replay.stdout.log`.
2. Lead data replay `generate.py --check`:
   `RESIDUAL_BATCH_DATA_REPLAY_RC=0`. It reconstructs the original inputs,
   residual slots, CSR rows, exact signed norms, rawData and datum witnesses;
   the 1467-line production file is byte-identical before and after. See
   `lead-data-replay.stdout.log` and `lead-data-replay-result.txt`.
   The `validation.json` output is explicitly the external-data pass, not a
   Lean proof. The existing source file is `worker-b/discovery.json`, not the
   absent reported `pilot.json`.
3. Registered build `lake build K28ResidualRowBatchOne:leanArts
   K28PilotElevenRows:leanArts` returned 0. The actual log repeats all twelve
   batch audits and all three wrapper audits, ends `Build completed
   successfully (26229 jobs)`. The compact receipt is
   `../pilot-eleven-rows/registered-build.result.txt`; the long dependency
   transcript is not committed.

The first producer attempt returned 1 before correcting diagnostics. It is
kept distinct from, and never substituted for, the final lead-validated file.
The current source was actually recompiled by the lead independently.
