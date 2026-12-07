# Source closure

The project builds 481 modules: 474 proof modules (the `K28FinalDimTwo`
dependency closure) plus the 7 audit modules under `proof/K28Audit/`.  Each
module is a root of the `K28Proof` Lake library, so every module can be built
individually with `lake build <Module>`.

The tracked closure contains:

- the normalized-factor integers, the localized integer ring, and the genuine
  class-group modulo-2 quotient used by the final statement
  (`K28Cubic`, `K28KummerWitness`, `K28KummerWitnessData`,
  `K28ActualCharacterData`, `K28ActualKummerCharacter`, `K28LargeRamified*`);
- the two complete 84-module even-valuation certificate trees
  (`K28NormCertTree110*`, `K28NormCertTree101*`) and soundness bridges
  (`K28NormParity*`);
- all nine small-prime fibre certificate chains (2, 3, 5, 7, 11, 13, 17, 19,
  48463): the actual primes, normalized Hensel square certificates and their
  fibre aggregations (`K28Two*`, `K28Three*`, `P5*`, `P7*`, `P11*`, `P13*`,
  `P17*`, `K28Nineteen*`, `K28Small48463*`, `K28*SmallSquares`);
- the three large-prime decompositions and Frobenius evaluations
  (`K28LargeRamifiedDecompositions`, `BigPrime*`, `FinalBits`);
- the complete 78-file CFT `Lib/` source closure under `proof/Lib/`;
- the final theorem `K28FinalDimTwo` and the audit sources `K28Audit.*`.

No abstract replacement class group, no `dim W = 2` premise, no class-group
generation hypothesis, and no extra axiom appears in this closure; the audit
module `K28Audit.All` fails the build if any published declaration depends on an
axiom outside `{propext, Classical.choice, Quot.sound}` (or on `sorryAx`).

All generated certificate sources needed by the final theorem are tracked as
Lean files.  Historical generators and old replay tooling are not needed to
check the proof and are intentionally not part of this branch.
