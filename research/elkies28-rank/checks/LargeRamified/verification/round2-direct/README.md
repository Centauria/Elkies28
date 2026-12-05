# Round 2 direct compilation

These logs are direct Lean 4.36.0 checks using the exact dependency `LEAN_PATH` recorded in
`../independence/run.jsonl`. They are not an incremental replay of the round-1 final theorem.

Successful checks:

- `K28LargeRamifiedClassCharacter.log`: generic principal-compatible ideal character to the
  real localized class-group-mod-two linear functional, with full signatures and axioms.
- `K28LargeRamifiedUpperBound.log`: the actual K28 relation
  `largeRamifiedClass 0 + largeRamifiedClass 1 + largeRamifiedClass 2 = 0` and
  `finrank (ZMod 2) ↥largeRamifiedW ≤ 2`, with full signatures and axioms.
- `K28KummerWitness-olean.log`: the real K28 Kummer witness infrastructure and its standard
  three-axiom report.
- `K28KummerArtinBridge.log`: generic Kummer local-square/even-valuation hypotheses through
  Artin reciprocity to a localized fractional-ideal character, with full signatures and axioms.

The generated large support-table file is not listed: its direct check hit deterministic
heartbeat timeouts, so it is not a verified deliverable.

No file in this directory is evidence that chi110/chi101 class characters, their independent
evaluations, or `finrank largeRamifiedW = 2` have been constructed. The Artin bridge is generic;
its concrete K28 `ha/hodd/heven/hsq` inputs remain unproved.
