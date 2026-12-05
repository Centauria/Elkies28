# Independent replay record

This directory is the result of a clean, non-incremental run of
`research/elkies28-rank/checks/LargeRamified/replay-independence.ps1` on the
`feat/k28-large-ramified-independence` branch.

- Toolchain: Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Target: `K28LargeRamifiedW`.
- Result: `52` modules scheduled and `52` succeeded; `not_started = 0`;
  `exit_status = 0` (`run.jsonl`, events `module_summary` and `finish`).
- `0052-K28LargeRamifiedW.log` contains the actual Lean command, the complete
  `#print sig` output, and the `#print axioms` report.
- Each of `largeRamifiedClass`, `largeRamifiedW`, and
  `ker_small_to_full_modTwo_eq_largeRamifiedW` depends only on
  `[propext, Classical.choice, Quot.sound]`.
- No `sorryAx`, Lean `error:`, or `declaration uses 'sorry'` occurs in these
  replay logs.

This record certifies only the real K28 classes, their span `W`, and the
localized-kernel restatement. It does **not** certify either class character,
`dim W ≥ 2`, `dim W ≤ 2`, or `dim W = 2`; see `../../INDEPENDENCE_STATUS.md`.
