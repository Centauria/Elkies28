# Round 2 direct compilation

These logs are direct Lean 4.36.0 checks using the exact dependency `LEAN_PATH` recorded in
`../independence/run.jsonl`. They are not an incremental replay of the round-1 final theorem.

Successful checks:

- `K28LargeRamifiedClassCharacter.log`: generic principal-compatible ideal character to the
  real localized class-group-mod-two linear functional, with full signatures and axioms.
- `K28LargeRamifiedUpperBound.log`: the actual K28 relation
  `largeRamifiedClass 0 + largeRamifiedClass 1 + largeRamifiedClass 2 = 0` and
  `finrank (ZMod 2) ↥largeRamifiedW ≤ 2`, with full signatures and axioms.
- `K28KummerWitness.log` and `K28KummerWitness-olean.log`: the real K28 Kummer witness
  infrastructure.
- `K28KummerWitnessData.log`: the generated explicit chi110/chi101 integral witnesses and
  nonzero theorems (only after this direct check exits successfully).

No file in this directory is evidence that chi110/chi101 class characters, their independent
evaluations, or `finrank largeRamifiedW = 2` have been constructed. The unfinished Artin bridge
is deliberately not listed as a successful artifact.
