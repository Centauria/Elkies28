# Clean checkpoint verification

## Result

All **54 of 54 local Lean modules rebuilt successfully**, including the standalone
`PrimeAbove26` endpoint. Every stage returned `exit=0`. The actual orchestrator
report ended `ALL_54_REBUILT` with `PrimeAbove26` last. The full captured log is
`build.log`.

- Source-dependency modules: 54 distinct modules, all included in this commit.
- Sum of the recorded per-stage Lean times: 275.682 seconds (serial).
- Endpoint stage time: 2.161 seconds.
- Entrypoint build against established dependencies: 2.20 seconds.
- `sorryAx` occurrences in the clean log: 0.
- Lean `error:` occurrences in the clean log: 0.
- Source-dependency SHA-256 entries reproduced: 54/54.
- Source/document whitespace checks pass. The raw `build.log` retains Lean's
  diagnostic lines ending in a space; a full-diff whitespace check reports those
  lines. The byte-exact log was not edited or hidden to clear that warning.

The endpoint prints only `propext`, `Classical.choice`, and `Quot.sound` for
`Elkies28.PrimeAbove26.ncard_primesAbove_eq_26`. The imported lower-bound and
infrastructure declarations printed in the clean log also use only that
standard axiom set. The clean build was not the official LeftToSolve checker; it
is the completed Lean proof build of this checkpoint.

Builds ran serially in `.scratch/26-place-build/out` without the established
project `.scratch/descent-export` import cache. `rebuild.py` verifies internal
imports and stops at the first failing stage. The rebuild does not instrument
peak RSS, so no whole-build peak-memory number is claimed. The log retains
non-fatal linter/deprecation warnings rather than deleting them.

## Content boundary

This checkpoint proves only the actual 26-place count. It does not assert an
unconditional rank upper bound or supply an `OMA.solution` for the exact Elkies
rank target. The dependencies include the separately established 28-point
lower bound and earlier generic conditional interfaces, retained because their
definitions and algebra are used by the checked fibre transport. Those
auxiliary declarations are not promoted to the target theorem. No class-group
generation, GRH, BSD, localized g_S bound, or global Kummer kill is imported
as a new assumption for this checkpoint. Other uncommitted project changes
remain outside this commit.

This is a source and reproducibility checkpoint in `Centauria/Elkies28`, not a
proof PR to `lefttosolve2/open-math-agents` and not a completed rank submission.
