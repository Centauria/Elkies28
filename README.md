# Elkies28

Research on the exact Lean 4 target from `FormalConjectures.Wikipedia.EllipticCurveRank`:

```lean
theorem rank_elkies28 : finrank ℤ elkies28.Point = 28
```

**Status: unresolved.** No `OMA.solution` or `OMA.disproof` has been produced.
The existing checked 28-point certificate gives the lower bound. The known
upper-bound proof (Klagsbrun–Sherman–Weigandt, arXiv:1606.07178) depends on GRH,
so it does not settle this unconditional statement.

## Contents

- `research/elkies28-rank/problem.md`: exact target and success conditions.
- `research/elkies28-rank/notes.md`: literature search, mathematical obstruction,
  existing-work screen and verification log.
- `research/elkies28-rank/checks/StatementAudit.lean`: focused curve and statement audit.
- `research/elkies28-rank/checks/GroupRankBridge.lean`: independently compiled generic
  `finrank` bridge supplied by an Ultramath member.
- `research/elkies28-rank/checks/finite_field_counts.py`: exact small-prime point counts
  by two implementations.
- `research/elkies28-rank/ledger.md`: Siege claims ledger, still open.

## Local audit

The audit uses the installed Lean 4.33.1 and Mathlib environment:

```sh
lean research/elkies28-rank/checks/StatementAudit.lean
```

This is a focused audit of the copied curve and proposition, not the official
Left-to-Solve submission checker and not a proof of the target.
