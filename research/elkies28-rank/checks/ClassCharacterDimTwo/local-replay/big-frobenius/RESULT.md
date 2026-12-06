# Big ramified Frobenius evaluation: compiled result

## Scope and exact conclusion

These are evaluations of the **genuine** `K28ActualKummerCharacter.factorCharacter`
(`ordinaryCharacter`) on the actual ideals `vr = (BigPrimeKummer.w, P1.w, P2.w)`.
Both unit arguments are the actual `chi110Unit` and `chi101Unit`, not a residual
`u_R+` representative, a symbolic `M0` placeholder, or a TSV assertion.

| character | Big | P1 | P2 |
|---|---:|---:|---:|
| χ110 | 1 | 0 | 1 |
| χ101 | 1 | 1 | 0 |

The corresponding `ordinaryCharacter_chi{110,101}_{big,p1,p2}` theorems are in
`BigPrimeTotals.lean` and `RepeatedPrimeTotals.lean`.  Their additive images are
the two vectors above.

`FinalBits.lean` and `LocalizedFrobeniusGeneric.lean` assemble:

- `ReconK28.BigFrobenius.repeated_chi110_values = ![1,0,1]`;
- `ReconK28.BigFrobenius.repeated_chi101_values = ![1,1,0]`;
- `ReconK28.BigFrobenius.agg_signed_chi110 = ![1,0,1]`;
- `ReconK28.BigFrobenius.agg_signed_chi101 = ![1,1,0]`;
- `ReconK28.BigFrobenius.localized_chi110_on_big = 1`;
- `Elkies28.LargeRamifiedDimTwo.largeRamifiedFrobeniusBits_chi{110,101}Functional`;
- `Elkies28.LargeRamifiedDimTwo.largeRamifiedW_finrank_eq_two`.

The last three localized/Frobenius theorems and the dimension theorem have four
explicit hypotheses: `heven110`, `hsq110`, `heven101`, `hsq101` at
`smallKPlaces`.  We do **not** claim an unconditional `dim W = 2` here: those
global valuation/local-square certificates remain separate inputs.  No `M0`
statement is substituted for this conclusion.

All imported external data is re-elaborated by Lean.  The residue generators
only emit large arithmetic certificates; there is no dependence of a proof on
TSV/GP text as an axiom.  `sorry`, `admit`, `native_decide`, and new axiom
headers are absent from the audited files.  The repeated final reports from
Lean contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Genuine-field local bridge (prototype)

`BigPrimePrototype.lean:32-84` tests the actual factor
`integralFactor (-14789589492236) 0` at the actual `BigPrimeKummer.w` above
20650099.  Coercion into a residue model gives its residue; a square-root
certificate implies completion-squareness via the integral residue map.
`GenericLocalEvaluation.lean:32-130` packages this as the generic bridge

```
residue nonsquare
  -> not IsSquare in (LocField w)
  -> hilbertSymbol w a (uniformizer w) ≠ 1
  -> ordinaryCharacter ... w.classGroupMk = 1
```

The valuation-0 and odd-place inputs are proved from the actual ideal/factor,
not supplied as TSV facts.  This gives the required minimum genuine-factor
prototype as well as the product bridges for both χ's at all three ideals.

## Reproducible compilation

From the repository root, with the existing Lean 4.36 DEPS installation:

```powershell
pwsh -File research/elkies28-rank/checks/ClassCharacterDimTwo/local-replay/big-frobenius/build_all.ps1
```

`build_all.ps1` removes and regenerates each owned numerical olean, then calls
`build_source_assembly.ps1`.  The latter materializes the two consumer-facing
root sources `K28ActualFunctionals.lean` and
`K28LargeRamifiedDimTwo.lean` in its own generated `source-build` directory,
uses that directory first in `LEAN_PATH`, and recompiles `FinalBits`,
`LocalizedFrobeniusGeneric`, `LargeRamified/src/K28BigPrimeFrobenius.lean`, and
`FinalConsumer.lean`.  `FinalConsumer` independently prints the signatures and
axioms through the actual last wrapper, instead of relying on a stale
source-root `.olean`.

Quick dispatch checks (using the existing verified dependency oleans):

```powershell
pwsh -File research/elkies28-rank/checks/ClassCharacterDimTwo/local-replay/big-frobenius/build_finalbits.ps1
python research/elkies28-rank/checks/ClassCharacterDimTwo/local-replay/big-frobenius/audit_sources.py
```

On this Windows session, use the Python executable displayed by
`load_workspace_dependencies`; the PATH `python` is not a working interpreter.

The main axiom reports are saved in:

- `RepeatedPrimeTotals.log`;
- `SourceAssembly-FinalBits.log`;
- `SourceAssembly-LocalizedFrobeniusGeneric.log`;
- `SourceAssembly-FinalConsumer.log`;
- `K28BigPrimeFrobenius.log`.

`RepeatedPrimeTotals.log` also records eight axioms reports: χ{110,101} residue
and ordinary character at the three non-big places, all standard.

The `FINAL_BUILD.txt` receipt records the exit code of the one-command rebuild.
The build copies and oleans are generated artifacts, not staged source files.
