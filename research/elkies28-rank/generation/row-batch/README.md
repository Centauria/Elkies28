# Bounded localized-row batch: source row 2

## Result

The first new candidate, actual source matrix row **2**, fits and has a compiled
Lean certificate in `proof/K28LocalizedNextRow.lean`.  Rows **3, 4, 5, 6, 7, 8,
and 9 were not attempted**, because this bounded pilot stops at its first
success.  Eight requested `rowCode` slots were materialized by the packed-page
decoder, but only source row 2 was decoded into a candidate CSR and arithmetically
tested.  No status is inferred for an unattempted row.

Row 2 has:

- producer values `a=-14792407431942`, `b=5` from `RelationInput.txt` line 3;
- exactly 23 decoded nonzero raw CSR entries: nine explicit SmallNine entries
  and fourteen selected actual `Datum` entries;
- no deleted nonzero raw coordinate and no unaccounted decoded entry;
- fourteen pairwise-distinct selected rational primes
  `41, 59, 107, 409, 641, 1063, 1459, 4211, 6679, 63649, 170669, 700471, 790693, 891707`;
- every selected signed coefficient and raw principal valuation exactly one;
- the complete factorization recorded in `discovery.json`, with residual
  cofactor 1 and factor product equal to the recorded literal absolute norm;
- actual nontrivial lookups raw `56406 → 56388`, `63083 → 63043`, and
  `70561 → 70476` for retained coordinates (all other selected coordinates
  happen to be equal, without assuming a global equality);
- actual external occurrence `KrylovData.pivotRow 4720 = 2`, hence
  `certifiedRow 4720 = 2` in Lean.

The selected `Datum` names, raw leaves/positions, roots, translated roots,
prime/exponent proof names, exact congruence quotients, divisibility checks,
and full norm factors are all literal data in `discovery.json`.

## Replay commands and actual receipts

Run from repository root.  `$py` below is
`C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe`.

```powershell
& $py -B research/elkies28-rank/generation/row-batch/discover.py --max-candidates 8
# DISCOVERY_RC=0; outer wall 394 ms.
```

The final discovery process itself recorded CPU **0.187500 s**, wall
**0.1965902000083588 s**, peak working set **88,510,464 bytes**, one Python
process.  It writes `discovery.json` and the captured transcript is
`discovery-run.log`.

```powershell
& $py -B research/elkies28-rank/generation/row-batch/validate.py
# VALIDATION_RC=0; outer wall 503 ms.
```

The independent validator writes `validation.json`; its transcript is
`validation-run.log`.  It does not import either generator.  It independently
replays the actual CSR decode, inverse/keep slots, producer line, raw leaves,
Datum literals, selected congruences and valuations, SmallNine support, full
norm division/residual, all requested certified-table matches, and source
hashes.

```powershell
& $py -B research/elkies28-rank/generation/row-batch/emit_lean.py
# EMIT_LEAN_RC=0 (the initial successful generation).
& $py -B research/elkies28-rank/generation/row-batch/emit_lean.py --check
# EMIT_CHECK_RC=0; confirms that the compiled source exactly matches a fresh
# rendering from the final discovery.json, without writing it.
```

```powershell
lake env lean -j1 proof/K28LocalizedNextRow.lean
# NEXT_ROW_LEAN_ATTEMPT1_RC=0
# NEXT_ROW_LEAN_ATTEMPT1_WALL_MS=136795
```

This was the **first and only** whole-file Lean attempt.  The full output is
`lean-attempt1.log`.  It includes the `#print` signatures and successful strict
axiom assertions:

- `nextRowOrdinaryPrime_eq`: `[propext, Classical.choice, Quot.sound]`;
- `localizedNextRow`: `[propext, Classical.choice, Quot.sound]`;
- `certifiedRow_4720`: `[propext, Quot.sound]`;
- `localizedNextRow_at_certifiedIndex`: `[propext, Classical.choice, Quot.sound]`.

There is one harmless `simpa` linter warning in `prime_cover`.  The lead has
independently replayed the same whole source file (with explicit olean/ilean outputs),
obtaining `THIRD_ROW_LEAD_RC=0`; the four strict assertions pass with the same
axiom lists. `lead-replay.stdout.log` contains the final signatures; the validation
and `emit_lean.py --check` receipts are also saved in this folder. The earlier owner
verification log was not relied on as the lead's acceptance.

Lean process peak
memory was not independently sampled (the <=2 GiB figure was a target, not a
claimed measurement).

## Lead registry build

`lake build K28LocalizedNextRow:leanArts K28PilotThreeRows:leanArts` was run on the
current registry after adding the new module and wrapper. The receipt is
`registered-build-result.txt`: **`THIRD_REGISTERED_RC=0`, elapsed 199758 ms**.
The large output includes new target theorem checks at `proof/K28LocalizedNextRow.lean:414-417`
and the wrapper `proof/K28PilotThreeRows.lean:33`: its assertion uses
`[propext, Classical.choice, Quot.sound]`; the final line reads
`Build completed successfully (25815 jobs)`.
`K28PilotThreeRows.localizedRows_at_pilotThreePositions` is a three-member
finite wrapper with positions 11730, 57766, 4720 and the same original
characterEvaluation. It asserts neither every selected row nor class generation.

## Final source and registry receipts

After trimming four trailing spaces in generated datum-vector lines, the renderer
was run with `--check` and matches the committed source exactly. The committed file
was directly replayed with `lake env lean -j1 -o ... -i ...`, yielding
**`THIRD_ROW_FINAL_DIRECT_RC=0`, elapsed 111170 ms**. `final-direct.stdout.log`
has the complete final signatures and all four permitted axiom assertions, including
the axiom-free-of-Classical-choice literal index proof; `final-direct-result.txt`
is the numerical receipt. An intervening two-target IR build on this same hash
(`final-build-result.txt`, source hash unchanged) ended in the middle of its worker
with `Lean exited with code 4294967295` and no elaboration diagnostic; this
unresolved process termination is not hidden or described as a mathematics result.
The earlier completed registry build verified the same proof declarations and
three-index wrapper before those whitespace-only changes, while the direct replay
above explicitly verifies the final committed source. This distinction is kept
rather than claiming a new successful complete IR rebuild.

## Exact compiled targets

```lean
Elkies28.K28LocalizedNextRow.localizedNextRow (χ : Character) :
  Amod.mulVec (characterEvaluation χ) (2 : Fin 149155) = 0

Elkies28.K28LocalizedNextRow.certifiedRow_4720 :
  certifiedRow (4720 : Fin 92618) = (2 : Fin 149155)

Elkies28.K28LocalizedNextRow.localizedNextRow_at_certifiedIndex (χ : Character) :
  Amod.mulVec (characterEvaluation χ) (certifiedRow (4720 : Fin 92618)) = 0
```

The last statement is a corollary by rewriting the literal equality, not an
assumed certificate or a renamed universal generation hypothesis.

## Algorithm differences and restrictions

`discover.py` imports the frozen `row-cert-data/generate.py` only for its exact
CSR/norm/raw-leaf/Datum routines and never modifies either frozen pilot script.
Its differences are stated in its docstring and in `discovery.json`:

- source rows are tested consecutively starting at 2, with no row-0 control or
  occurrence-priority reordering;
- only eight requested matrix row codes are materialized, with first-success
  termination before decoding later candidates;
- `FullData.invCode` is inspected at actual support coordinates, followed by
  `keepCode` only at proposed retained coordinates; no full keep/raw array is
  built;
- only requested `Columns.txt` rows and certified-table matches are retained;
- every support prime is divided to its exact norm multiplicity.  Nonunit
  residuals, unclassified factors, deleted non-small coordinates, failed
  roots/valuations, duplicate selected rational primes, and unaccounted nonzero
  entries are obstacles, never values forced to zero.

All arithmetic is CPU/GPU-independent exact Python integer arithmetic and local
literal-file parsing.  No enumeration of all matrix rows, full raw-array
materialization, GF(2) elimination, Smith/BDF computation, large class-group
calculation, global raw-prime injectivity, retained-generation assumption, or
new global analytic search was used.  Total Python work was far below the 600 s
budget, and the single Lean run used one job (`-j1`).  Nothing was committed.

This is genuine B4 arithmetic for one additional actual localized relation.  It
does **not** establish B5, a global family of row relations, ordinary class-group
generation/surjectivity, class-character cancellation on unsupported outside
fibres, or a vanishing defect/generation hypothesis.  No `hrows`, `hgen`,
`δ=0`, or forbidden shortcut is an input to the production proof.
