# Lead acceptance: corrected direct residual factorization

The original sole GP attempt, with its malformed inspection loops, is rejected and retains the original `attempt.*` files. `README.md` describes that historical failed attempt. It is not the receipt for the accepted replay.

The later `lead-residual-factor.gp` retains the checked arithmetic literal prefix and adds only braced `for`/`if` inspection bodies. See `lead-inspection-only.diff`. Its raw output directory is `lead-out/`.

## Independent lead replay

`replay_current.py` verifies the corrected source SHA256, **exactly fourteen** output-destination substitutions, and reversibility of those substitutions to recover the inspected source. It copies the source with only the output directory renamed to `lead-replay/`, creates a preparation record for the copied script, and reuses the inspected `lead_run_once.py` process logic with the corresponding destination parameters. It does not copy the agent's result as a lead result.

The GP execution is new, separately timestamped, under a single-process 2 GiB address cap and a 240-second external timer, with fresh stdout/stderr/process records. The runner requires the previously rejected artifacts to remain unchanged and rejects unexpected GP syntax, arithmetic, or warning messages.

The final step loads `lead_reconcile.py` and changes only its output-directory parameter, then performs zero further GP calls. It independently parses all three factor presentations, recomputes ideal norms and the exponent-weighted norm product, and verifies the raw, per-factor and serialized matches.

## Actual externally checked result

- Raw GP return code **25**, intentional noncandidate exit, not a parser failure.
- `literalFactorCallReturned`, `factorbackR0`, `factorStructureOK`: all `true`.
- `unexpectedGPWarningsOrErrors`: empty; exactly the two permitted stack warnings.
- Factor count: **13**.
- `factorbackAccepted` and `completeFactorizationAccepted`: both `true`.
- `allFactorsDegreeOneNormPrimeAndPBelow1202630`: `false`.
- `candidate`: `false`.

The reconciled ideal-norm factorization is:

```text
2^14 * 3^1 * 3^1 * 3^3 * 5^2 * 5^2 * 49 * 121 * 169 * 17^4 * 19^2
  * 159846942003696835621259 * 61742465429062365078598589
= 741934510046105573509821347925098690503754815144901758384085026129920000.
```

In each displayed small-prime exponent, `3^1` occurs at two distinct degree-one ideals and `5^2` likewise at two distinct degree-one ideals. The factors above 7, 11 and 13 each have inertia degree two, exponent one, and ideal norm 49, 121 and 169. The two final factors have inertia degree one and the displayed large actual ideal norm. Each actual factor vector is retained in `lead-replay/factor-reconciliation.txt`.

The retained-label lookup correctly did not execute: unsupported factors were already present. This does not imply that another representative of the same class cannot be retained-supported. There is no nonprincipality, nonmembership, modulo-square-generation, evaluation-kernel-zero or rank conclusion.

## Commands and immutable failed experiment

- Fresh execution: repository-local DSH Python `replay_current.py --run`, from a missing `lead-replay` directory.
- Zero-GP verification: `replay_current.py --verify-only`.
- Actual process, inputs, stdout/stderr hashes and caps: `lead-replay/attempt.result.json` and `attempt.command.json`.
- Independent mathematical reconciliation: `lead-replay/reconciliation.json` and `factor-reconciliation.txt`.
- Source and replay-machine hashes: `lead-replay/artifact-hashes.json`.

The old broken GP run, raw rejected result records, setup scripts and input-label preparation are not promoted to positive arithmetic evidence. Large old output directories, temporary preparation data and rejected candidate-like files are not required to reproduce or understand the verified ledger.

Mathematical level: external exact arithmetic experiment with independently replayed raw and per-factor guards, **not** a Lean proof or a universal class-group statement.
