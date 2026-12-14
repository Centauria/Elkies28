# K28 retained quadratic characters

This is a bounded **A-side** component of the retained/Kummer route. It is not an exact class-number, global-index, allRows, hidden-Kummer or `rank_elkies28` result.

## Actual objects and theorem

`proof/K28RetainedQuadratic.lean` uses the actual signed `FullData` retained slots, `ordinaryPrime`, the root-data prime ideals and their genuine residue maps. It proves

```lean
theorem retained_short_nonsquares : ∀ c : Fin 22 → ZMod 2, c ≠ 0 →
    ¬ IsSquare (binaryElement shortUnit c : K28Cubic.K) ∧
      ¬ IsSquare (-(binaryElement shortUnit c : K28Cubic.K))
```

The 22 by 22 matrix over `ZMod 2` has a checked two-sided inverse. Its entries are the quadratic characters of the actual `shortZ` witnesses at 22 retained split primes, all congruent to 1 modulo 4. No map from the characteristic-zero field to a finite field is used.

`retained_rawPrime`, `retained_ordinaryPrime` and `retained_ordinaryClass` connect the certificate to the actual presentation objects. This is stronger than a detached matrix calculation, but it does not yet construct the hidden Kummer generators required by the A+B argument.

## Candidate format and independent checking

`candidates.txt` has 22 records:

```text
raw | root namespace | datum | p | rawRoot | translatedRoot | eta | mask
```

The producer `screen_candidates.py` reads the committed root datum and actual `shortZ` sources. `verify_candidates.py` independently reparses the underlying integers, checks exact primality, polynomial roots, the model-transport and eta identities, staged Euler signs, and full binary row reduction. It also recomputes `FullData.keep` and checks that the raw and retained indices agree.

`generate_lean.py` emits the actual Lean declarations. The theorem uses `retainedDatum.residueMap`, not a new axiomatized residue interface. The ordinary row-relation and surjectivity assumptions `hrows/hpi` are absent.

## Replay

Use plain native Python 3.12 with only the standard library; runtime `uv`, Bash, native M4RI and PARI are not needed. From the repository root:

```powershell
$python = 'C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe'
& $python research/elkies28-rank/checks/K28RetainedQuadratic/replay.py `
  --out .scratch/k28-retained-quadratic-replay-new
exit $LASTEXITCODE
```

The output directory must be new. The single entry point runs candidate regeneration, independent verification, byte-for-byte Lean regeneration, Lake build and direct source elaboration. It then parses the real `#print axioms` output for all 16 public declarations and performs a declaration-anchored forbidden-token scan. `REPLAY_OK.txt` is emitted only after every check succeeds.

Individual commands are also available:

```powershell
& $python research/elkies28-rank/checks/K28RetainedQuadratic/screen_candidates.py --check
& $python research/elkies28-rank/checks/K28RetainedQuadratic/verify_candidates.py
& $python research/elkies28-rank/checks/K28RetainedQuadratic/generate_lean.py --check
lake build K28RetainedQuadratic
lake env lean -j1 proof/K28RetainedQuadratic.lean
```

## Remaining work

The retained rank-22 character data alone does not determine the rank of the full class group. Still required are the reverse construction of Kummer generators for hidden class characters, their local-square properties and joint square-class independence, followed by the `allRows`/presentation argument. Exact ordinary class number and the complete numerical global-index/odd-primary certificate remain separate open tasks.
